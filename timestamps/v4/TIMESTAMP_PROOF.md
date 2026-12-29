# Cryptographic Timestamp Proof — paper_d4-crystallization-steep-forces (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_d4-crystallization-steep-forces (v4)`
- **Proof Package Generated:** `2026-12-29 23:09:56 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `bcca0cc2d7e433e5b0045786a8d43f160626237d96ac75cca0086534f23806b1`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-29 23:09:55 UTC** (signed by DigiCert, serial `0x3118E61926706AB9DB2DD212C6AB4520`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-29 23:09 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `d4_crystallization_steep_forces_v4.pdf` | 803,270 | `c4ea717338886574b19cb45a6fc2bd164cf6aad6516f0feb55291546740bac0a` |
| `d4_crystallization_steep_forces_v4.tex` | 185,983 | `f18b51b0e0d07be6b31a10c731e1279addd3a0cfa35b7b5b917044fe544a72a8` |
| `d4_crystallization_steep_forces_v4_source.zip` | 56,823 | `0ea26f9cf54e9d8157418b761b7900de9386477bc6310f39a46ff6f2f36cc99c` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `bcca0cc2d7e433e5b0045786a8d43f160626237d96ac75cca0086534f23806b1`) at **`2026-12-29 23:09:55 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `d4_crystallization_steep_forces_v4.pdf.tsr` certifies `d4_crystallization_steep_forces_v4.pdf` (SHA-256 `c4ea717338886574b19cb45a6fc2bd164cf6aad6516f0feb55291546740bac0a`) at **`2026-12-29 23:09:55 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `bcca0cc2d7e433e5b0045786a8d43f160626237d96ac75cca0086534f23806b1`) — **Pending Bitcoin confirmation — submitted 2026-12-29 23:09 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `d4_crystallization_steep_forces_v4.pdf.ots` certifies `d4_crystallization_steep_forces_v4.pdf` (SHA-256 `c4ea717338886574b19cb45a6fc2bd164cf6aad6516f0feb55291546740bac0a`) — **Pending Bitcoin confirmation — submitted 2026-12-29 23:09 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25770532
- **GitHub:** https://github.com/david44hello/paper_d4-crystallization-steep-forces/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25770532`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_d4-crystallization-steep-forces/tree/v4`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_d4-crystallization-steep-forces`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_d4-crystallization-steep-forces (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `d4_crystallization_steep_forces_v4.pdf` and `d4_crystallization_steep_forces_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
