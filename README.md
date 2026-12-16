# Integer Relations and Quantitative Bounds for Translational Covering Densities

**Yuki Fujita** · Independent Researcher · ORCID: [0009-0006-0581-6828](https://orcid.org/0009-0006-0581-6828)

**Preliminary research draft for GitHub dissemination.** This repository is maintained by the author (GitHub: `Fuji123-INIAD`). The draft has not been submitted to a venue or reviewed by human experts. AI systems (Chat 6 Pro, 6.2 Sol, 6.2 Astra, and 6.3 Astra) performed a substantial majority of the research, proof development and drafting; the author's own independent verification remains pending. Historical priority remains unresolved. Original Lean and verification/build code: MIT; original manuscript, documentation and research data: CC BY 4.0, subject to [license scope](LICENSING.md). See [the disclosure](DISCLOSURE.md).

[Paper (PDF)](paper/main.pdf) · [Source](paper/main.tex) · [28 results and Lean declarations](lean/INDEX.md) · [Verification](VERIFICATION.md) · [Literature and disclosure](DISCLOSURE.md) · [Citation](CITATION.cff) · [Licensing](LICENSING.md)

How much of a finite pattern do we need to know to estimate the fewest translates that cover a lattice? We measure density by the infimum of periodic centre fractions. Short integer relations encode which nearby combinations of marked points coincide. The paper bounds how much density can change when longer relations are discarded.

## Results

* **Locality (§2).** For positive relative error ε and k ≥ 2 marks, the sufficient radius is 2√2 ⌈(k−1)(1+1/ε)⌉. The ball is closed and Euclidean. For saturated relation groups we take the saturation of the short rows. For general groups we use their integer span to preserve torsion.
* **Projection (§3).** Let a finite nonempty set T generate a finite-rank free lattice Λ by differences. For a positive-rank subgroup L, project onto its real span by a linear retraction P and choose an inner product there. If a real linear map A on that span satisfies ⟨(A−I)t,t⟩ ≥ max over a,b ∈ T of ⟨P(a−b),t⟩ for every nonzero t ∈ L, then the density of the image of T in Λ/L is at most det(A) times the source density. L need not be saturated. The periodic witness assertion uses rational P.
* **Radius (§§4–5).** Rank-dependent thresholds give another upper bound. For coordinate vectors e,f and integer n ≥ 1, the set {0,(n+1)e,f,f+ne} has 4c−1 ≥ 1/(24n+10), uniformly over periods. With four distinct marks and relation rank at most one, the liminf of ε R₄,₁(ε) as ε tends to zero from above is at least 1/12. This gives the inverse-linear order. The best leading constant remains undetermined here.

The link between anisotropic counting and density in 3.1 and the uniform four-point bound in 5.1 are **candidate contributions**. Historical priority is unresolved. The locality coefficient follows from known ingredients. See [attribution and three outstanding full-text comparisons](DISCLOSURE.md). No general rationality theorem, universal periodic attainment or unconditional equality decision is claimed.

## Read or reproduce

The supplied PDF is ready to read. From a clean copy run `sha256sum -c SHA256SUMS` to check listed files. With Tectonic 0.17.0, Python 3, Bash and standard Unix tools, run `bash paper/build.sh`. This compiles in a temporary directory, checks citations and the result index, and writes to `paper/build/`. The inputs are 13 TeX files and one BibTeX database. Tectonic needs standard support files including plainurl and Latin Modern and may download them on first use. The generated bibliography is also included for comparison. Tool and font versions can change PDF bytes.

For Lean, follow [the pinned environment and commands](VERIFICATION.md). A prior independent AI review checked the correspondence of all 28 numbered results and replayed 2,190 logical declarations. Lean checks encoded propositions. Human expert review, the author's own independent verification and a fresh Lean run on this copy remain pending.

## 日本語概要

有限個の点を平行移動して格子を覆うとき、短い整数関係だけから必要な中心の密度をどこまで推定できるかを調べます。3.1 では格子の商への射影と被覆密度を結び、5.1 では平面4点の族について周期によらない下界を示します。どちらも寄与候補で、歴史的初出は未確定です。公開文献に基づく調査を行いましたが、Schmidt–Tuller I・II と Schmidt の計3件は本文のAI利用許諾が未確認で、本文比較も未実施です。使用モデルは Chat 6 Pro、6.2 Sol、6.2 Astra、6.3 Astra です。Lean と独立AI査読の対象は番号付き28結果です。著者本人の理解と独立検証、人間の専門家による査読は完了していません。著者は Yuki Fujita（Independent Researcher、ORCID: 0009-0006-0581-6828）です。ライセンスは Lean ソース・検証コードが MIT、論文・文書・研究データが CC BY 4.0 です。権利が存在し許諾できる範囲に限ります。GitHubでの研究途中の成果の共有を目的とし、学術誌等への投稿・掲載とは区別します。
