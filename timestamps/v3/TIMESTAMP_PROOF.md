# Cryptographic Timestamp Proof — paper_d4-crystallization-steep-forces (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_d4-crystallization-steep-forces (v3)`
- **Proof Package Generated:** `2026-12-24 04:06:24 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `42d650bad5cbd7094681b7ab67f3baba416465c610b8037dd08cbacf7edec35c`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 04:06:18 UTC** (signed by DigiCert, serial `0x08705EEF8A7ED4FF1E54941B732AC1C8`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 04:06 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `d4_crystallization_steep_forces_v3.pdf` | 883,400 | `2547bc0cc974b31e2618d0d1e2f360ef38e3eb32f9d70ae536019b8131f3b9aa` |
| `d4_crystallization_steep_forces_v3.tex` | 156,214 | `ccfeee6eb59527cbacd3841f14a9d728933d901459136cc0777075cc1dc1c60b` |
| `d4_crystallization_steep_forces_v3_source.zip` | 50,795 | `ca7995b54cd4c2544a81b66c867a16b19e327ce8d053afefdd11a71ec155648f` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `42d650bad5cbd7094681b7ab67f3baba416465c610b8037dd08cbacf7edec35c`) at **`2026-12-24 04:06:18 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `d4_crystallization_steep_forces_v3.pdf.tsr` certifies `d4_crystallization_steep_forces_v3.pdf` (SHA-256 `2547bc0cc974b31e2618d0d1e2f360ef38e3eb32f9d70ae536019b8131f3b9aa`) at **`2026-12-24 04:06:18 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `42d650bad5cbd7094681b7ab67f3baba416465c610b8037dd08cbacf7edec35c`) — **Pending Bitcoin confirmation — submitted 2026-12-24 04:06 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `d4_crystallization_steep_forces_v3.pdf.ots` certifies `d4_crystallization_steep_forces_v3.pdf` (SHA-256 `2547bc0cc974b31e2618d0d1e2f360ef38e3eb32f9d70ae536019b8131f3b9aa`) — **Pending Bitcoin confirmation — submitted 2026-12-24 04:06 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25582075
- **GitHub:** https://github.com/david44hello/paper_d4-crystallization-steep-forces/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25582075`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_d4-crystallization-steep-forces/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_d4-crystallization-steep-forces`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `d4_crystallization_steep_forces_v3.pdf` and `d4_crystallization_steep_forces_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
