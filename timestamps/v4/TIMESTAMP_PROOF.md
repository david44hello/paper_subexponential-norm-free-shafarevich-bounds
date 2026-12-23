# Cryptographic Timestamp Proof — paper_subexponential-norm-free-shafarevich-bounds (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_subexponential-norm-free-shafarevich-bounds (v4)`
- **Proof Package Generated:** `2026-12-23 15:30:49 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `9c22e3c70bda7bca4197f92ec7c65379948cb224f6d196dfbcb29b15cfdbd81a`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 15:30:47 UTC** (signed by DigiCert, serial `0x65C1D6FE88267E3BEAA72EBC578521B0`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 15:30 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `subexponential_norm_free_shafarevich_bounds_v4_frozen.pdf` | 916,491 | `e737cb106f86dfbabf0d1bd93739e95b6ed48ddbf3cb3b514d692e5a01efc61e` |
| `subexponential_norm_free_shafarevich_bounds_v4_source.zip` | 47,965 | `fff490c2a04c9c5cfb64d3aa7422bb9003b880565c967c467f689869ee65d7b2` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `9c22e3c70bda7bca4197f92ec7c65379948cb224f6d196dfbcb29b15cfdbd81a`) at **`2026-12-23 15:30:47 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `subexponential_norm_free_shafarevich_bounds_v4_frozen.pdf.tsr` certifies `subexponential_norm_free_shafarevich_bounds_v4_frozen.pdf` (SHA-256 `e737cb106f86dfbabf0d1bd93739e95b6ed48ddbf3cb3b514d692e5a01efc61e`) at **`2026-12-23 15:30:47 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `9c22e3c70bda7bca4197f92ec7c65379948cb224f6d196dfbcb29b15cfdbd81a`) — **Pending Bitcoin confirmation — submitted 2026-12-23 15:30 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `subexponential_norm_free_shafarevich_bounds_v4_frozen.pdf.ots` certifies `subexponential_norm_free_shafarevich_bounds_v4_frozen.pdf` (SHA-256 `e737cb106f86dfbabf0d1bd93739e95b6ed48ddbf3cb3b514d692e5a01efc61e`) — **Pending Bitcoin confirmation — submitted 2026-12-23 15:30 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25570620
- **GitHub:** https://github.com/david44hello/paper_subexponential-norm-free-shafarevich-bounds/tree/v4
- **Wayback Machine** (`https://zenodo.org/records/25570620`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_subexponential-norm-free-shafarevich-bounds/tree/v4`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_subexponential-norm-free-shafarevich-bounds`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_subexponential-norm-free-shafarevich-bounds (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `subexponential_norm_free_shafarevich_bounds_v4_frozen.pdf` and `subexponential_norm_free_shafarevich_bounds_v4_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
