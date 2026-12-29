"""Shared HTML helpers for Lean source, paper and proof pages."""
import hashlib
import html
import json


def esc(text):
    return html.escape(str(text), quote=True)


def esc_text(text):
    return html.escape(str(text), quote=False)


def anchor_for(name):
    return "decl-" + hashlib.sha256(name.encode("utf-8")).hexdigest()[:20]


def schema_breadcrumbs(items):
    return {
        "@type": "BreadcrumbList",
        "@id": items[-1][1] + "#breadcrumb",
        "itemListElement": [
            {"@type": "ListItem", "position": index, "name": name, "item": url}
            for index, (name, url) in enumerate(items, 1)
        ],
    }


def breadcrumb_html(items):
    return '<nav class="breadcrumbs" aria-label="Breadcrumb">' + " / ".join(
        f'<a href="{esc(url)}">{esc(name)}</a>' for name, url in items
    ) + "</nav>"


def page_head(title, description, canonical, schemas, css):
    payload = json.dumps({"@context": "https://schema.org", "@graph": schemas}, ensure_ascii=False)
    payload = payload.replace("</", "<\\/")
    return f"""<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="color-scheme" content="dark light"><meta name="theme-color" content="#080c0a">
<title>{esc(title)}</title><meta name="description" content="{esc(description)}">
<link rel="canonical" href="{esc(canonical)}"><meta name="robots" content="index,follow">
<script type="application/ld+json">{payload}</script>
<style>{css}
.breadcrumbs{{font-size:12px;margin:18px 0;color:var(--muted)}}
.breadcrumbs a{{color:var(--accent)}}
.module-list{{list-style:disc;padding-left:22px}}
.module-list li{{margin:5px 0;overflow-wrap:anywhere}}
pre.source-code{{max-width:100%;overflow-x:auto;white-space:pre;tab-size:4;padding:12px 0;background:var(--code-bg);border:1px solid var(--line)}}
pre.source-code code{{white-space:pre;overflow-wrap:normal;background:none;padding:0}}
.code-line{{display:block;min-height:1.45em}}
.line-number{{display:inline-block;width:4.5em;padding:0 12px 0 0;text-align:right;color:var(--faint);user-select:none}}
.line-text{{white-space:pre}}
.decl-anchor{{display:inline-block;width:0;height:0;overflow:hidden}}
.declaration-annotation{{display:block;margin-left:2em;font-size:11px;white-space:normal;overflow-wrap:anywhere}}
.paper-item-links,.supporting-declaration{{display:inline;float:none;margin-left:0;font-size:11px;white-space:normal;overflow-wrap:anywhere}}
.paper-item-link{{color:var(--accent-2)}}
.supporting-declaration{{color:var(--faint)}}
.paper-doc-summary{{color:var(--muted);font-size:12px;max-width:850px}}
.declaration-note,.lean-reading{{color:var(--muted);font-size:11px;white-space:normal;overflow-wrap:anywhere}}
.lean-reading{{color:var(--faint)}}
.paper-idea{{color:var(--ink);max-width:900px}}
.item-list{{list-style:disc;padding-left:22px}}
.item-list li{{margin:9px 0;overflow-wrap:anywhere}}
.item-fallback{{color:var(--muted);font-size:12px}}
.proof-steps{{list-style:decimal;padding-left:24px}}
.proof-steps li{{margin:18px 0;padding-left:4px}}
.proof-step-head{{display:flex;gap:9px;align-items:baseline;flex-wrap:wrap}}
.proof-kind{{font-size:11px;letter-spacing:.08em;text-transform:uppercase;color:var(--accent)}}
.proof-lean,.proof-source{{margin:8px 0;overflow-wrap:anywhere;color:var(--muted);font-size:12px}}
.proof-task,.proof-question,.proof-scope{{color:var(--muted)}}
.proof-empty{{color:var(--muted)}}
.target-step{{border-left:2px solid var(--accent);padding-left:12px}}
</style></head>"""
