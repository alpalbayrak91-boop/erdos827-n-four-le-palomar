# Digest-pinned reproducible clean-room verification environment for Erdos 827 Palomar package
FROM debian:bookworm@sha256:1d04200c2ece1d4d75a2a6f8e11ebce7d86a2ae28b34bb2c9cbb3ee9f4953e75

ENV DEBIAN_FRONTEND=noninteractive \
    ELAN_HOME=/opt/elan \
    PATH=/opt/elan/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin

RUN apt-get update -qq && \
    apt-get install -y -qq --no-install-recommends \
      bubblewrap ca-certificates curl git openssl python3 xz-utils zstd && \
    rm -rf /var/lib/apt/lists/*

RUN curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | \
    sh -s -- -y --no-modify-path --default-toolchain leanprover/lean4:v4.37.0-rc1

WORKDIR /work
COPY . /work

RUN python3 scripts/check-lean-sources.py && \
    python3 scripts/verify-slsa-provenance.py && \
    lake exe cache get && \
    lake build && \
    ./scripts/verify-print-axioms.sh

CMD ["./scripts/verify-comparator.sh"]
