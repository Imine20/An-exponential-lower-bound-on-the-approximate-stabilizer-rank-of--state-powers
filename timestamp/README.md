# Verifying the two RFC 3161 timestamps

DigiCert issued a separate signed response for each file. Both responses report **2026-12-13 06:12:36 UTC** in the signed `genTime` field. The source and PDF have different message imprints, nonces and serial numbers. Each row below identifies the exact byte sequence covered by its own response.

| File | Bytes | SHA-256 |
| --- | ---: | --- |
| [approximate_stabilizer_rank.tex](../approximate_stabilizer_rank.tex) | 62742 | `758bcc9a16d7b484529470f4399331fb63a1bdb19d86b7d6c50bc096f441b613` |
| [approximate_stabilizer_rank.pdf](../approximate_stabilizer_rank.pdf) | 367878 | `3bdbff77dcb48d3dbb4e692b536aac614e4053b7bc12f15e06d438b563702ce0` |

| File | Nonce (hex) | Token serial (hex) | Evidence |
| --- | --- | --- | --- |
| TeX | `54ADF16CCF474B8F2A5E051C470C0638` | `67C443444D60B4520514DDEF4E28065C` | [Request](approximate_stabilizer_rank.tex.tsq) · [Reply](approximate_stabilizer_rank.tex.tsr) |
| PDF | `41A3AE607C2ACC619946B1A53B57F4DB` | `F72DE92AA8FF1A2DF2F639E74ED259AA` | [Request](approximate_stabilizer_rank.pdf.tsq) · [Reply](approximate_stabilizer_rank.pdf.tsr) |

The timestamp policy identifier in both tokens is `2.16.840.1.114412.7.1`. The [checksum file](../SHA256SUMS) includes the SHA-256 digests of both requests, both original replies, the paper files and the two certificate files. Only the paper files have their own signed timestamps.

## What was checked

The [DigiCert timestamp service](https://knowledge.digicert.com/general-information/rfc3161-compliant-time-stamp-authority-server) at `http://timestamp.digicert.com` received two DER requests containing SHA-256 imprints, independently generated nonces and the request for signing certificates. Both replies have status `granted` (0).

For each reply, OpenSSL 3.5.8 verified the signature and certificate chain twice, first against the saved request including its nonce and then against the original file bytes. The .NET RFC 3161 and CMS checks also confirmed the imprints, nonces and signatures. The signer’s critical extended key usage contains only time stamping (`1.3.6.1.5.5.7.3.8`). Certificate revocation was not checked.

The signer embedded in each reply is **DigiCert SHA256 RSA4096 Timestamp Responder 2026 1**. Its issuer is [DigiCert Trusted G4 TimeStamping RSA4096 SHA256 2025 CA1](issuer.pem). The self-signed [DigiCert Trusted Root G4](DigiCertTrustedRootG4.pem) was exported independently from the Windows trusted root store. Its DER SHA-256 fingerprint matches [DigiCert’s published fingerprint](https://knowledge.digicert.com/general-information/digicert-trusted-root-authority-certificates).

```text
55:2F:7B:DC:F1:A7:AF:9E:6C:E6:72:01:7F:4F:12:AB:F7:72:40:C7:8E:76:1A:C2:03:D1:D9:D2:0A:C8:99:88
```

## Reproduce the checks

Run these commands from the repository root in a POSIX shell with OpenSSL 3 and GNU coreutils. Check the root fingerprint against an independent trusted copy or DigiCert’s listing before relying on the root in this repository.

```sh
sha256sum -c SHA256SUMS
openssl x509 -in timestamp/DigiCertTrustedRootG4.pem -noout -subject -issuer -fingerprint -sha256
```

Compare the message imprints and nonces in the request and reply. The two verification commands for each file should each report `Verification: OK`.

```sh
set -e
for ext in tex pdf; do
  file="approximate_stabilizer_rank.$ext"
  request="timestamp/$file.tsq"
  reply="timestamp/$file.tsr"
  openssl ts -query -in "$request" -text
  openssl ts -reply -in "$reply" -text
  openssl ts -verify -queryfile "$request" -in "$reply" \
    -CAfile timestamp/DigiCertTrustedRootG4.pem -untrusted timestamp/issuer.pem
  openssl ts -verify -data "$file" -in "$reply" \
    -CAfile timestamp/DigiCertTrustedRootG4.pem -untrusted timestamp/issuer.pem
done
```

## Interpreting the times

The build computer recorded a source modification time of 06:13:10 UTC and a PDF creation time of 06:13:48 UTC on the same day. These local readings are later than the signed time by 34 and 72 seconds, respectively. The clocks were not independently synchronized for this check. Both signed imprints match the files above.

Subject to trust in the timestamp authority and its clock, each token supports the existence of the corresponding bytes by the signed time. It establishes neither authorship nor priority and does not validate the mathematical argument.
