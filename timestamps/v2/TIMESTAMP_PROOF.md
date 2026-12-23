# Cryptographic Timestamp Proof — paper_d4-crystallization-steep-forces (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_d4-crystallization-steep-forces (v2)`
- **Proof Package Generated:** `2026-12-23 03:28:22 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `16f175b0fadf504d5e70f3b15d930e97b66c1f770c871d32d0bcdc1ecd2af7a6`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 03:28:16 UTC** (signed by DigiCert, serial `0x669E7EDA30682916E0DBE7804FA73C17`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 03:28 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `d4_crystallization_steep_forces_v2_frozen.pdf` | 881,775 | `11d4533b6361dfea7d94c9e965399e4b17a702b002c7beb8b1f75bf80303a1b3` |
| `d4_crystallization_steep_forces_v2.tex` | 155,562 | `12f1726a44c73b4e7c5efd57824d284aceb36151fb6a3ba971e577f437decfff` |
| `d4_crystallization_steep_forces_v2_source.zip` | 50,700 | `bd008050f0723604f81cfb335defa59f649b8cd9966155bca0b4bd7e8752686c` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `16f175b0fadf504d5e70f3b15d930e97b66c1f770c871d32d0bcdc1ecd2af7a6`) at **`2026-12-23 03:28:16 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `d4_crystallization_steep_forces_v2_frozen.pdf.tsr` certifies `d4_crystallization_steep_forces_v2_frozen.pdf` (SHA-256 `11d4533b6361dfea7d94c9e965399e4b17a702b002c7beb8b1f75bf80303a1b3`) at **`2026-12-23 03:28:16 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `16f175b0fadf504d5e70f3b15d930e97b66c1f770c871d32d0bcdc1ecd2af7a6`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:28 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `d4_crystallization_steep_forces_v2_frozen.pdf.ots` certifies `d4_crystallization_steep_forces_v2_frozen.pdf` (SHA-256 `11d4533b6361dfea7d94c9e965399e4b17a702b002c7beb8b1f75bf80303a1b3`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:28 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25550680
- **GitHub:** https://github.com/david44hello/paper_d4-crystallization-steep-forces/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25550680`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_d4-crystallization-steep-forces/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_d4-crystallization-steep-forces`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `d4_crystallization_steep_forces_v2_frozen.pdf` and `d4_crystallization_steep_forces_v2_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
