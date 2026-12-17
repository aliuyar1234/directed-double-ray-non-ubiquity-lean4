# Sources and priority check

**Checked 17 December 2026.** The question is whether every digraph containing arbitrarily many pairwise vertex-disjoint consistently oriented double rays already contains countably many. The local proof gives a negative answer. No prior answer to that precise question surfaced in the searches below. A search cannot establish priority over unpublished work, material outside these indexes or results missed by the queries.

## Identifying the problem

Problem numbers refer to the indicated arXiv versions. The proof in this package uses no theorem from these papers as a logical premise. The classification corollary in the paper does use the published result for orientations with turns.

| Primary source | Relevance to this result |
| --- | --- |
| R. Halin, [Die Maximalzahl fremder zweiseitig unendlicher Wege in Graphen](https://doi.org/10.1002/mana.19700440109), 1970 | The classical positive result for undirected double rays, cited as Satz 3 by Hamann and Heuer. I checked the bibliographic record and the later papers' descriptions. |
| F. Gut, T. Krill, F. Reich, [Ubiquity of oriented rays](https://arxiv.org/abs/2210.06952v3), [journal version](https://doi.org/10.1002/jgt.23114) | Problem 1.3 asks the consistently oriented double-ray question. |
| F. Gut, T. Krill, F. Reich, [On the ubiquity of oriented double rays](https://arxiv.org/abs/2310.09857v2), [journal version](https://doi.org/10.1002/jgt.23216) | Theorem 1.3 covers orientations with at least one turn. Problem 1.4 leaves zero turns open. The construction here addresses exactly that case. |
| M. Hamann, K. Heuer, [An end degree for digraphs](https://arxiv.org/abs/2412.01514v2), [journal version](https://doi.org/10.1002/jgt.70084) | Theorem 4.1 has no disjoint pair of opposite signs. The graph here has arbitrarily large finite mixed families in one end. This answers Problem 4.2 negatively. Proposition 4.4 concerns finite joining in an end. The present proof joins the tails explicitly. |
| M. Hamann, K. Heuer, [On ubiquity problems in infinite digraphs](https://arxiv.org/abs/2602.22912v1) | Problems 1.1 and 1.3 ask about the directed double ray and the disjoint union of opposite rays. Theorems 1.2 and 1.4 give reductions to one end. Theorem 5.1 relates the two questions. Our example also answers Problem 5.2 negatively for every positive fixed number of rays. It leaves Problem 5.3 untouched. |

In particular the older example cannot serve as this counterexample by itself. A disjoint ray and anti-ray are necessary even to contain one directed double ray. The construction here uses alternating orientations of finite cyclic strips. The argument for excursions between consecutive strips is needed even after proving that a single crossing cannot change groups.

## Search record

The file [priority.json](verification/priority.json) records the successful public queries with timestamps, response hashes, returned identifiers where applicable, the GitHub searches and hashes of the four principal arXiv PDFs. Search results can change. Query windows are not exhaustive bibliographies.

| Source | Check and finding |
| --- | --- |
| arXiv, 2024–2026 and earlier | Searched mathematical combinatorics by title, combinations of double rays, anti-rays, digraphs and ubiquity, and the precise orientation phrases. The exact phrase searches returned [2310.09857](https://arxiv.org/abs/2310.09857) and [2602.22912](https://arxiv.org/abs/2602.22912). I read the relevant problem statements and theorem scopes in the full texts. |
| zbMATH Open | Title searches for ubiquity with rays or digraphs returned [7903757](https://zbmath.org/7903757), [8035805](https://zbmath.org/8035805) and [902968054](https://zbmath.org/902968054) as database document IDs. The records identify the two Gut–Krill–Reich papers and the Hamann–Heuer preprint. |
| OpenAlex | Searched the topic and [citations to the orientation paper and the 2026 reduction](https://api.openalex.org/works?filter=cites:W4406084636%7CW7131859188). The citation query returned the Hamann–Heuer reduction. Examined nearby results on directed ends and grids. |
| Crossref | Searched the directed and oriented double-ray terms, checked the classical references and checked the published metadata for the two orientation papers and the end-degree paper. The [end-degree record](https://api.crossref.org/works/10.1002/jgt.70084) gives the December 2026 issue. |
| DataCite and Zenodo | The targeted [DataCite query](https://api.datacite.org/dois?query=%22double%20ray%22%20AND%20ubiquity) returned the orientation and reduction preprints. Three [Zenodo searches](https://zenodo.org/api/records?q=%22double%20ray%22%20AND%20ubiquity&size=25) covering the terminology and the problem ID yielded no corresponding record. |
| Left to Solve | The [problem page](https://lefttosolve.com/p/arxiv-2310.09857) and [wiki](https://wiki.lefttosolve.com/api/problem/arxiv-2310.09857) list the affirmative implication. The wiki returned one open root, zero solved, and only the statement file. This package proves its negation. |
| Palomar and Nilradical | Searched the [Palomar registry](https://data.palomar-registry.org/api/v1/results?q=double%20ray) for double ray, DoubleRay, HasDisjointDoubleRays, ubiquity and digraph. Checked [Nilradical's catalogue](https://nilradical.ai/) and sitemap for the terms and paper numbers. No matching solved entry surfaced. |
| Formal Conjectures and GitHub | Searched [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures) and GitHub code, repositories and issues for the phrase and related Lean declarations. The [Toolbloxindex metadata](https://github.com/Toolbloxindex/solved-problems/blob/df0a6227cefb33c4807ce70ccdd5406a73189686/formalizations/arxiv-2310.09857/meta.json) explicitly marks the problem open and has no proof. The [indexed dossier](https://github.com/oneski/left-to-solve-dossiers/blob/ee93dd2262342373d7c0042b1ca7c5209fbb241d/dossiers/arxiv-2310.09857.md) also lists it as open. Hits on formalizations of 2412.01514 concern the earlier end-degree results. |
| Erdős Problems and Web Archive | The [double ray](https://www.erdosproblems.com/search/double%20ray) and [ubiquity](https://www.erdosproblems.com/search/ubiquity) searches had no entries. Checked stored copies of the [orientation paper](https://web.archive.org/web/20250512133426/https://arxiv.org/abs/2310.09857), the [reduction](https://web.archive.org/web/20260308040656/https://arxiv.org/abs/2602.22912) and the [12 December Left to Solve page](https://web.archive.org/web/20261212184637/https://lefttosolve.com/p/arxiv-2310.09857). These agree with the historical open status. |

The initial live checks in all required categories preceded formalization. I supplemented them with the complete public statement and publication details during review. A supplementary Semantic Scholar request was rate-limited and is not used as evidence. An initially oversized Zenodo query was repeated at the public page size. No priority claim is based on a failed request.

## Scope of verification

The [independent statement file](lean/Interface.lean) contains no project imports. Its first formulation uses joint injectivity, and its second separates per-copy injectivity from disjointness. This is the same mathematical convention as the [published Lean statement](https://github.com/Toolbloxindex/solved-problems/blob/df0a6227cefb33c4807ce70ccdd5406a73189686/formalizations/arxiv-2310.09857/statement.lean). The proof here uses ordinary type-theoretic functions and binary relations and is self-contained with the Lean standard distribution. It does not import the external Mathlib statement or claim upstream acceptance.
