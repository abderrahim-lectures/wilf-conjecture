#!/usr/bin/env python3
"""Write the exact completion certificate JSON for D5 (5,38) from saved files.
All numbers are exact Python integers or strings (SHA-256 / paths); no floats.
"""
import hashlib, json, os, sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
REPO = os.path.abspath(os.path.join(ROOT, '..', '..', '..'))
PKG = os.path.join(REPO, 'research', 'topheavy-beyond-9', 'D5_q5_L38')
CELL = os.path.join(PKG, 'cells', 'q5_L38')
CH = os.path.join(CELL, 'search_chunks')

def sha(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()

def main():
    cert = {
        'cell': [5, 38],
        'status': 'EXCLUDED_SEARCH_COMPLETE_ZERO_LEAVES',
        'statement': 'All 929 deterministic search chunks (30,425 width-feasible q=5, |L|=38 rows) completed with leaves=valid=found=0; cell (5,38) excluded; q=5 implies |L|>=39.',
        'chunks_total': 929,
        'chunks_done': 929,
        'rows_total': 30425,
        'nodes_total': 4296202453,
        'leaves_total': 0,
        'valid_total': 0,
        'found_total': 0,
        'our_range': {
            'lo': 544, 'hi': 928,
            'chunks_done': 385,
            'rows_done': 9625,
            'nodes_done': 882693088,
            'chunks_to_outputs_sha256_manifest': 'status/chunks_544_928_outputs.sha256',
            'chunks_to_outputs_sha256_manifest_sha256': sha(os.path.join(ROOT, 'status', 'chunks_544_928_outputs.sha256')),
        },
        'hashes': {
            'width_feasible_q5_L38.txt': sha(os.path.join(CELL, 'width_feasible_q5_L38.txt')),
            'chunks_manifest.txt': sha(os.path.join(CH, 'chunks_manifest.txt')),
            'search_v7_canonical.txt': sha(os.path.join(CELL, 'search_v7_canonical.txt')),
            'search_v7_all.out': sha(os.path.join(CELL, 'search_v7_all.out')),
            'search_chunk_stats.txt': sha(os.path.join(CELL, 'search_chunk_stats.txt')),
            'search_partial_stats.txt': sha(os.path.join(CELL, 'search_partial_stats.txt')),
            'search_residual_chunks.txt': sha(os.path.join(CELL, 'search_residual_chunks.txt')),
            'package_VERIFY_saved_only.out': sha(os.path.join(PKG, 'logs', 'VERIFY_saved_only.out')),
            'package_manifest_entries': 2188,
        },
        'prior_partial_snapshot': {
            'search_partial_stats.txt_sha256': sha(os.path.join(ROOT, 'prior_partial_snapshot', 'search_partial_stats.txt')),
            'search_residual_chunks.txt_sha256': sha(os.path.join(ROOT, 'prior_partial_snapshot', 'search_residual_chunks.txt')),
        },
        'concurrent_range_159_543': {
            'log': 'logs/coord_159_543.log',
            'log_sha256': sha(os.path.join(ROOT, 'logs', 'coord_159_543.log')),
            'note': 'chunks 159..543 completed concurrently by another campaign worker; exact completion verifier validates all 929 outputs uniformly',
        },
        'verifier': 'research/topheavy-beyond-10/D5_38/verify_d5_38_completion.py',
        'reproduction_command': 'bash research/topheavy-beyond-10/D5_38/verify_d5_38_completion.sh --rerun',
        'package_reproduction_command': 'bash research/topheavy-beyond-9/D5_q5_L38/run_all.sh --saved-only',
    }
    out = os.path.join(ROOT, 'certs', 'd5_q5_L38_completion_certificate.json')
    with open(out, 'w') as f:
        json.dump(cert, f, indent=1, sort_keys=True)
        f.write('\n')
    print('WROTE', out)
    print('CERT_SHA256', sha(out))
    return 0

if __name__ == '__main__':
    sys.exit(main())
