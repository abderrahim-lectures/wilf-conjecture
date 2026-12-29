/* Link numbered paper items to their checked Lean declaration anchors. */
(function () {
  "use strict";

  const linkedLayers = new Set();
  let pendingClick = null;
  let pendingLink = null;
  let pendingTime = 0;

  function cancelPendingClick() {
    if (pendingClick) window.clearTimeout(pendingClick);
    pendingClick = null;
    pendingLink = null;
    pendingTime = 0;
  }

  function escapeRegExp(text) {
    return text.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
  }

  function makeLink(item) {
    const link = document.createElement("a");
    link.className = "paper-pdf-link";
    link.dataset.paperLabel = item.label;
    if (item.declarations && item.declarations.length) {
      const declaration = item.declarations[0];
      link.href = "../../" + declaration.url;
      link.title = "Open Lean declaration: " + declaration.name;
      link.setAttribute("aria-label", item.kind + " " + item.number + ": open Lean declaration " + declaration.name);
    } else {
      link.href = "../../" + item.fallback;
      link.title = "No direct Lean declaration is recorded. Open the paper code index.";
      link.setAttribute("aria-label", item.kind + " " + item.number + ": no direct declaration; open paper code index");
    }
    link.target = "_blank";
    link.rel = "noopener";
    return link;
  }

  function textNodes(layer) {
    const walker = document.createTreeWalker(layer, NodeFilter.SHOW_TEXT | NodeFilter.SHOW_ELEMENT);
    const nodes = [];
    let text = "";
    while (walker.nextNode()) {
      const node = walker.currentNode;
      if (node.nodeType === Node.ELEMENT_NODE) {
        if (node.nodeName === "BR") text += "\n";
        continue;
      }
      if (!node.nodeValue) continue;
      nodes.push({node, start: text.length, end: text.length + node.nodeValue.length});
      text += node.nodeValue;
    }
    return {nodes, text};
  }

  function headingRange(layer, item) {
    const pattern = new RegExp("\\b" + escapeRegExp(item.kind) + "\\s*" +
      escapeRegExp(item.number) + "(?:\\s*\\((?:[^()]|\\([^()]*\\))*\\))?\\s*\\.", "g");
    const content = textNodes(layer);
    let match;
    while ((match = pattern.exec(content.text)) !== null) {
      const start = match.index;
      const end = start + match[0].length;
      let startNode, endNode, startOffset, endOffset;
      for (const entry of content.nodes) {
        if (!startNode && start >= entry.start && start < entry.end) {
          startNode = entry.node;
          startOffset = start - entry.start;
        }
        if (end > entry.start && end <= entry.end) {
          endNode = entry.node;
          endOffset = end - entry.start;
          break;
        }
      }
      if (!startNode || !endNode) continue;
      // A heading starts at the start of its PDF text span, after optional whitespace.
      if (startNode.nodeValue.slice(0, startOffset).trim()) continue;
      const range = document.createRange();
      range.setStart(startNode, startOffset);
      range.setEnd(endNode, endOffset);
      return range;
    }
    return null;
  }

  function localRect(layer, rect) {
    const parent = layer.offsetParent || layer;
    const parentRect = parent.getBoundingClientRect();
    const style = getComputedStyle(layer);
    const origin = style.transformOrigin.split(" ").map(value => parseFloat(value) || 0);
    const originX = parentRect.left + (parent.clientLeft || 0) + layer.offsetLeft + (origin[0] || 0);
    const originY = parentRect.top + (parent.clientTop || 0) + layer.offsetTop + (origin[1] || 0);
    const matrix = new DOMMatrix(style.transform === "none" ? "matrix(1, 0, 0, 1, 0, 0)" : style.transform).inverse();
    const points = [
      [rect.left, rect.top], [rect.right, rect.top],
      [rect.left, rect.bottom], [rect.right, rect.bottom],
    ].map(([x, y]) => matrix.transformPoint(new DOMPoint(x - originX, y - originY)));
    const xs = points.map(point => point.x);
    const ys = points.map(point => point.y);
    const left = Math.min(...xs);
    const top = Math.min(...ys);
    return {left, top, width: Math.max(...xs) - left, height: Math.max(...ys) - top};
  }

  function updateHeading(layer, heading) {
    const rects = Array.from(heading.range.getClientRects());
    while (heading.links.length > rects.length) heading.links.pop().remove();
    rects.forEach((rect, index) => {
      if (!heading.links[index]) {
        heading.links[index] = makeLink(heading.item);
        layer.appendChild(heading.links[index]);
      }
      const link = heading.links[index];
      const local = localRect(layer, rect);
      link.style.left = local.left + "px";
      link.style.top = local.top + "px";
      link.style.width = Math.max(local.width, 4) + "px";
      link.style.height = Math.max(local.height, 4) + "px";
    });
  }

  function updateLayer(layer) {
    if (!layer.isConnected) {
      linkedLayers.delete(layer);
      return;
    }
    for (const heading of layer.paperHeadings || []) updateHeading(layer, heading);
  }

  function scheduleUpdate(layer) {
    if (layer.paperUpdatePending) return;
    layer.paperUpdatePending = true;
    window.requestAnimationFrame(() => {
      layer.paperUpdatePending = false;
      updateLayer(layer);
    });
  }

  function updateAll() {
    for (const layer of linkedLayers) scheduleUpdate(layer);
  }

  function clearLayer(layer) {
    for (const heading of layer.paperHeadings || []) {
      heading.range.detach();
      for (const link of heading.links) link.remove();
    }
    layer.paperHeadings = [];
    layer.paperLabels = new Set();
  }

  function linkHeading(layer, item) {
    if (!item || !item.label || !item.kind || !item.number || !item.pdf) return false;
    if (!layer.paperHeadings) clearLayer(layer);
    if (layer.paperLabels.has(item.label)) return true;
    const range = headingRange(layer, item);
    if (!range) return false;
    const heading = {item, range, links: []};
    layer.paperHeadings.push(heading);
    layer.paperLabels.add(item.label);
    linkedLayers.add(layer);
    updateHeading(layer, heading);
    if (!layer.paperResizeObserver && "ResizeObserver" in window) {
      layer.paperResizeObserver = new ResizeObserver(() => scheduleUpdate(layer));
      layer.paperResizeObserver.observe(layer);
    }
    return heading.links.length > 0;
  }

  function hitLink(layer, x, y) {
    updateLayer(layer);
    for (const link of layer.querySelectorAll(".paper-pdf-link")) {
      const rect = link.getBoundingClientRect();
      if (x >= rect.left && x <= rect.right && y >= rect.top && y <= rect.bottom) return link;
    }
    return null;
  }

  function attach(items) {
    const byPdf = new Map();
    for (const item of items) {
      if (!byPdf.has(item.pdf)) byPdf.set(item.pdf, []);
      byPdf.get(item.pdf).push(item);
    }
    const file = new URLSearchParams(window.location.search).get("file");
    if (!file) return;
    const pdfName = new URL(file, window.location.href).pathname.split("/").pop();
    const records = byPdf.get(pdfName) || [];

    function linkPage(pageNumber, layer) {
      if (!pageNumber || !layer) return;
      window.setTimeout(() => {
        clearLayer(layer);
        for (const item of records.filter(record => record.page === pageNumber)) {
          linkHeading(layer, item);
        }
      }, 0);
    }

    const application = window.PDFViewerApplication;
    application.eventBus.on("textlayerrendered", function (event) {
      const pageNumber = event.pageNumber || (event.source && event.source.pageNumber);
      const layer = event.source && event.source.textLayer;
      linkPage(pageNumber, layer && layer.div);
    });
    for (const name of ["scalechanging", "rotationchanging", "pagesupdate"]) {
      application.eventBus.on(name, updateAll);
    }
    window.addEventListener("resize", updateAll);

    // A cached PDF can render before the item index arrives.
    for (const layer of document.querySelectorAll(".page .textLayer")) {
      const page = layer.closest(".page");
      linkPage(Number(page && page.dataset.pageNumber), layer);
    }
  }

  document.addEventListener("dblclick", cancelPendingClick);

  document.addEventListener("click", function (event) {
    if (event.target.closest(".paper-pdf-link")) return;
    const layer = event.target.closest(".textLayer");
    if (!layer || event.button !== 0) return;
    if (event.detail > 1) {
      cancelPendingClick();
      return;
    }
    const selection = window.getSelection();
    if (selection && !selection.isCollapsed) return;
    const link = hitLink(layer, event.clientX, event.clientY);
    if (!link) return;
    event.preventDefault();
    const now = Date.now();
    if (pendingLink === link && now - pendingTime < 600) {
      cancelPendingClick();
      return;
    }
    cancelPendingClick();
    pendingLink = link;
    pendingTime = now;
    pendingClick = window.setTimeout(() => {
      cancelPendingClick();
      link.click();
    }, 500);
  });

  document.addEventListener("DOMContentLoaded", function () {
    fetch("../../code/paper-items.json")
      .then(response => {
        if (!response.ok) throw new Error("paper item index returned " + response.status);
        return response.json();
      })
      .then(data => attach(data.items || []))
      .catch(error => console.warn("Paper-item links are unavailable:", error.message));
  });
})();
