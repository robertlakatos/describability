# Árnyékok és tárgyak: a Turing-géppel való előállíthatóság megfigyelési határai, gépi ellenőrzéssel

*[English version](README.md) · Magyar változat*

<p align="center">
  <a href="https://describability.netlify.app/?lang=hu"><img src="assets/cover-hu.png" width="820" alt="Ember vagy gép? Egy lámpást tartó leány áll a sárga fátyol előtt, amelyen két árnyék látszik. Játszd végig a böngészőben."></a>
</p>

> **[Játszd végig: Ember vagy gép?](https://describability.netlify.app/?lang=hu)** Tizennégy rövid próba egy mesében, amelyekben a cikk eredményeit magad is kipróbálhatod. Minden éjszaka végén ott vannak a hozzá tartozó tételek és a Lean-nevük. A játék szemlélteti az eredményeket, nem része a bizonyításoknak.

[![Lean Action CI](https://github.com/robertlakatos/describability/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/robertlakatos/describability/actions/workflows/lean_action_ci.yml)
[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25763883-blue)](https://doi.org/10.5281/zenodo.25763883)

Ez a projekt az [„Árnyékok és tárgyak: a Turing-géppel való előállíthatóság megfigyelési határai”](https://doi.org/10.5281/zenodo.25763883)
című cikk eredményeit ellenőrzi a [Lean 4](https://lean-lang.org/) tételbizonyítóban, a
[Mathlib](https://github.com/leanprover-community/mathlib4) könyvtárra építve. A cikk minden
számozott tétele, lemmája, állítása és következménye formalizálva van, átvett feltétel és
`sorry` nélkül, és ugyanígy a bizonyítással ellátott számozatlan kijelentések és háttérállítások
is. A bizonyításokat a Lean kernele mellett két független ellenőrző is elfogadja. A definíciós
választások egyenértékűsége a tankönyvi alakkal is bizonyított (Kleene normálforma-tétele, a
Suslin–Kleene-tétel, a PA-kalkulus és a tankönyvi PA egyenértékűsége). Ami nincs formalizálva
(a cikk egy irodalmi hivatkozása és a gépmodell választása), azt lent az 5. szakasz sorolja fel. A tárhely neve (`describability`) történeti: a cikk egy korábbi
címéből származik.

Részletes, körönkénti munkanapló és minden eltérés indoklása: [`REPORT.md`](REPORT.md).

---

## 1. A probléma

A cikk kérdése: **tesztelhető-e egy rendszer viselkedési adataiból, hogy a rendszer nem
Turing-gép?** A kérdés a gépi mechanizmusról szóló vita (Lucas, Penrose, Gödel diszjunkciója)
megfigyelési oldala. Nem azt kérdezi, mit tud egy elme bizonyítani, hanem azt, mit tudhatunk meg
véges megfigyelésekből arról, hogy egy viselkedés előállítható-e formális rendszerrel.

**A modell.**

- **Viselkedés.** A kérdések rögzített felsorolására adott válaszok végtelen sorozata,
  ω ∈ {0,1}^ℕ. Tanúsítványokkal: y ∈ ℕ^ℕ.
- **Megfigyelés.** Egy véges kezdőszelet, ω↾n.
- **Hipotézis.** Viselkedések egy H halmaza, például „az ágens pontosan az igaz
  Π₁-mondatokat állítja”.
- **Tesztelő módszer.** Egy M függvény a véges kezdőszeleteken, amely „igen”-t vagy „nem”-et
  mond. A cikk két osztályt vizsgál: tetszőleges módszereket (3.1. pont) és kiszámítható
  módszereket (a 3.2. ponttól).
- **Tesztelhetőségi fogalmak** (Kelly hierarchiája):
  - *biztosan igazolható:* ω ∈ H ⇔ M valamikor „igen”-t mond;
  - *biztosan cáfolható:* a komplementer biztosan igazolható;
  - *határértékben igazolható:* ω ∈ H ⇔ M egy idő után mindig „igen”-t mond;
  - *határértékben cáfolható:* a komplementer határértékben igazolható.

  Ha M kiszámítható, a fogalom *effektív*.
- **Minden gépet kizár.** H egyetlen eleme sem kiszámítható sorozat (H ∩ K = ∅).

**Az eredmények két csoportja.**

1. *Negatív eredmények.*
   - Véges megfigyelés a kiszámíthatóságot sem igazolni, sem cáfolni nem tudja.
   - A nem kiszámíthatóság még határértékben sem igazolható.
   - Helyes formális rendszer egy rá jellemző korlát fölött semmilyen adatsor bonyolultságát
     nem bizonyíthatja (Chaitin).
   - A véletlen nem kiszámítható viselkedést eredményezhet, nem kiszámítható képességet
     azonban nem.
2. *A határ pontosítása.*
   - Kiszámítható tesztelővel is léteznek minden gépet kizáró, biztosan cáfolható hipotézisek,
     például „az ágens válaszai PA teljes, ellentmondásmentes bővítését adják”.
   - Igen–nem válaszok esetén minden ilyen hipotézis kontinuum sok viselkedést enged meg
     (9. tétel). Ezért egyetlen kiszámíthatatlan viselkedés előírása még határértékben sem
     igazolható.
   - Ha az ágens tanúsítványokat is ad, a határ eltolódik. Minden aritmetikus képesség
     tanúsítható biztosan cáfolható hipotézissel (13. állítás és 14. tétel).
   - Nem hiperaritmetikus képesség viszont semmilyen formátumban nem tanúsítható így
     (14(b), 15. következmény).
   - Megfordítva: minden hiperaritmetikus képesség tanúsítható effektíven biztosan cáfolható
     hipotézissel (14(a) tétel; ismert eredmény, lásd „Az eredmények eredete”).
     A határ tehát pontosan a hiperaritmetikus függvényeknél húzódik.

---

## 2. Mit bizonyítottunk

Az alábbi táblázat a cikk minden számozott eredményét a Lean-tételhez rendeli. A tételnevek a
`Describability` névtérben vannak; a Cantor-téri rész a `Describability.CantorSpace` névtérben.

Az itteni pont- és táblázatszámok a cikk megjelent, 1.0-s változatáéi
([doi:10.5281/zenodo.25763883](https://doi.org/10.5281/zenodo.25763883)); a „B.9.” a cikk B. függelékének
pontja, ott áll a pontos állítás. A „B.” utáni szám az állítás száma. Két szakszó eltér: a *tanúsítvány*
a cikkben „tanú”, a *tanúsítási formátum* „tanúformátum”. A Lean-fájlok kommentjei korábbi kéziratok
számozását követik; lásd lent: „Pontszámok a Lean-kommentekben”.

### 1–6. tétel: a megfigyelés alapvető korlátai (3.1. pont; pontos állítások: B.1–B.6.)

| A cikkben | Tartalom | Lean | Fájl |
| --- | --- | --- | --- |
| 1. tétel (a) | Minden nem üres, biztosan igazolható hipotézisnek van kiszámítható eleme | `thm1a_computable` | `Thm2.lean` |
| 1. tétel (b) | K sem biztosan igazolható, sem biztosan cáfolható (tetszőleges módszerrel) | `thm1b` | `Thm2.lean` |
| 2. tétel | ¬K (nem kiszámítható) még határértékben sem igazolható | `thm2` | `Thm2.lean` |
| 3. tétel | Chaitin: van c_F, amely fölött F semmilyen x-re nem bizonyítja, hogy KC(x) > c_F | `thm3`, `thm3_data`; bithosszal: `thm3_bits`, `thm3_bits_data`; minden additívan optimális gépre (a szokásos KC): `thm3_optimal`, `thm3_optimal_data`, `optimal_univ` | `Chaitin.lean`, `ChaitinOptimal.lean` |
| 4. tétel (a) | A szabályos érme 1 valószínűséggel nem kiszámítható sorozatot ad | `thm4a`, `thm4a_ae` | `Coin.lean` |
| 4. tétel (b) | Amit véletlent használó gép pozitív valószínűséggel előállít, az kiszámítható | `thm4b`; a megfordítása: `thm4b_converse` | `Thm4bc.lean` |
| 4. tétel (c) | Nem kiszámítható f-re KK_f nem biztosan igazolható, és véletlent használó gép 0 valószínűséggel valósítja meg | `thm4c` | `Thm4bc.lean` |
| 5. tétel | Megszámlálható sok kivétellel egyetlen p torzítású érme törvénye sem írható le egy rögzített formális nyelvben | `thm5` | `Coin.lean` |
| 6. tétel | Minden törvényhez, n-hez és ε > 0-hoz van kiszámítható törvény, amelynek első n megfigyelése legfeljebb ε teljes variációs távolságra van | `thm6`, `thm6_event` | `FiniteRes.lean` |

### 7–12. állítás: kiszámítható tesztelők (3.2. pont; pontos állítások: B.7–B.12.)

| A cikkben | Tartalom | Lean | Fájl |
| --- | --- | --- | --- |
| 7. lemma (a), (b) | Eff. határértékben igazolható H Π⁰₁-osztályok egyesítése; eff. biztosan cáfolható H maga Π⁰₁-osztály | `lemma7a`, `lemma7b` | `Thm9.lean` |
| 8. lemma | Kiszámítható Π⁰₁-osztály izolált pontja kiszámítható | `lemma8`; véges ábécére `Alphabet.lemma8_fin` | `Lemma8.lean`, `FiniteAlphabet.lean` |
| 9. tétel | Nem üres, gépeket kizáró, eff. határértékben igazolható vagy biztosan cáfolható H kontinuum számosságú | `thm9_limit`, `thm9_refutable`; véges ábécére `Alphabet.thm9_limit_fin`, `Alphabet.thm9_refutable_fin` | `Thm9.lean`, `FiniteAlphabet.lean` |
| 10. következmény | Kontinuumnál kisebb, gépeket kizáró H effektíven sem igazolható, sem cáfolható | `cor10`, `cor10_singleton` | `Thm9.lean` |
| 11. lemma | Az igaz Π₁-mondatok halmaza T nem eldönthető; a hamisak felsorolhatók | `lemma11a`, `lemma11b`; T komplementere kiszámíthatóan felsorolható: `lemma11_compl_re`; tetszőleges felsorolásra `Pi1Enum.lemma11a`, `Pi1Enum.lemma11b` | `Lemma11.lean`, `Enumerations.lean` |
| 12. állítás, H1 | Π₁-helyesség | `prop12_H1_arith`, `Pi1Enum.prop12_H1` | `Prop12.lean`, `Lemma11.lean`, `Enumerations.lean` |
| 12. állítás, H2 | Π₁-teljesség | `prop12_H2_arith`, `Pi1Enum.prop12_H2` | `Prop12H2.lean`, `Enumerations.lean` |
| 12. állítás, H3 | Π₁-igazság, H3 = {χ_T} | `prop12_H3_arith`, `Pi1Enum.prop12_H3` | `Prop12.lean`, `Lemma11.lean`, `Enumerations.lean` |
| 12. állítás, H4 | PA teljes, ellentmondásmentes bővítései | `prop12_H4`; σ-felsorolással `SentEnum.prop12_H4P` | `Prop12H4.lean`, `Reindexing.lean` |

A `Pi1Enum.*` tételek a Π₁-mondatok *tetszőleges* kiszámítható, minden Π₁-mondatot felsoroló
felsorolására szólnak (a cikk „egy rögzített kiszámítható felsorolás”-a), a `SentEnum.*`
tételek pedig a mondatok tetszőleges kiszámítható, ismétlés nélküli felsorolására.

A 12. állítás táblázata (a cikk 4. táblázata), ahogy a Lean-tételek kimondják:

| | minden gépet kizár | eff. biztosan cáfolható | eff. határértékben cáfolható | eff. határértékben igazolható |
| --- | --- | --- | --- | --- |
| H1 | nem | igen | igen | igen |
| H2 | nem | nem | igen | nem |
| H3 | igen | nem | igen | nem |
| H4 | igen | igen | igen | igen |

### 13–15. állítás: tanúsítványok (3.3. pont; pontos állítások: B.13–B.15.)

| A cikkben | Tartalom | Lean | Fájl |
| --- | --- | --- | --- |
| 13. állítás | A Tarski-tanúkkal megadott H5 egyelemű, eff. biztosan cáfolható, és minden gépet kizár; χ_TA-nak van ilyen formátuma | `prop13_singleton`, `prop13_refutable`, `prop13_excludes`, `prop13_format`; a cikk ábrázolásában (y ∈ ℕ^ℕ, σ-felsorolás) `SentEnum.H5P_eq_singleton`, `prop13_refutableP`, `prop13_excludesP`, `prop13_formatP` | `Prop13.lean`, `Arith.lean`, `Tarski.lean`, `Reindexing.lean` |
| 14. tétel (a) | Minden hiperaritmetikus f-nek van eff. biztosan cáfolható tanúsítási formátuma | `thm14_converse` | `Thm14Converse.lean` |
| 14. tétel (b) | Nem hiperaritmetikus f-nek nincs Σ¹₁ (így eff. biztosan cáfolható vagy határértékben igazolható) hipotézisű formátuma | `thm14b`, `thm14b_special` | `Hyp1.lean` |
| 14. tétel, a (b) utáni jellemzés | f pontosan akkor hiperaritmetikus, ha van eff. biztosan cáfolható formátuma; ugyanez határértékben igazolható és Σ¹₁ formátumokra | `thm14_iff`, `thm14_iff_limit`, `thm14_iff_sigma11` | `Thm14Converse.lean`, `PaperSupplement.lean` |
| B.14., aritmetikus eset (az (a) bizonyításában) | Aritmetikus f-hez már a H5 hipotézis is ilyen formátumot ad | `thm14a`; a cikk ábrázolásában `SentEnum.thm14aP` | `Prop13.lean`, `Reindexing.lean` |
| 15. következmény, W | A kiszámítható jólrendezések felismerésének nincs ilyen formátuma | `cor15` | `Hyp2.lean` |
| 15. következmény, O | Kleene O felismerésének sincs | `cor15_O` | `Hyp3.lean` |

### Számozatlan, de bizonyított kijelentések

| A cikkben | Lean | Fájl |
| --- | --- | --- |
| B.12.: H4 (PA teljes bővítései) kontinuum számosságú | `H4_card` | `Remarks.lean` |
| B.12.: H3 = H1 ∩ H2 = {χ_T} | `H3_eq_inter` | `Remarks.lean` |
| B.12.: H2 és H3 topologikusan zárt, nem kiszámítható módszerrel biztosan cáfolható | `H2_closed_refutable`, `H3_closed_refutable` | `Remarks.lean` |
| B.13.: ha f nem kiszámítható, minden formátumának hipotézise kizárja a gépeket | `certFormat_excludes` | `Remarks.lean` |
| B.9., „A válaszformátum szerepe”: korlátlan válaszokra a 9. tétel nem érvényes (megállási idős ellenpélda) | `unbounded_counterexample` | `Remarks.lean` |
| B.13.: χ_TA nem kiszámítható (a megállási problémára való visszavezetéssel, ahogy a cikkben) | `chiTA_not_computable` | `Arith.lean` |
| A.5., C.3.: az aritmetikai igazság nem definiálható (Tarski) | `tarski_undefinability`, `tarski_TA_not_definable` | `Undefinability.lean` |
| A.3.: biztosan igazolható = nyílt (mindkét irány); a topologikus korlátok effektív módszerekre is érvényesek | `surelyVerifiable_iff_isOpen`, `surelyVerifiable_of_eff`, `limitVerifiable_of_eff` | `Background.lean` |
| A.5.: Π⁰₁-osztályok = kiszámítható fák ágai; van nem üres Π⁰₁-osztály kiszámítható elem nélkül | `pi01_iff_tree`, `exists_pi01_no_computable` | `Background.lean` |
| B.13.: a 7. lemma ℕ^ℕ-ben; Π⁰₁ ⇔ eff. biztosan cáfolható | `lemma7a_N`, `lemma7b_N`, `effSurelyRefutableN_iff_pi01` | `Background.lean` |
| B.9., „A válaszformátum szerepe”: a 8. lemma és a 9. tétel véges ábécére | `Alphabet.lemma8_fin`, `Alphabet.thm9_limit_fin`, `Alphabet.thm9_refutable_fin` | `FiniteAlphabet.lean` |
| C.2.: Π₁-kvantorblokk egyetlen ∀-ra vonható | `pi1_block` | `Enumerations.lean` |
| B.12.: H4 a σ-felsorolással is kontinuum számosságú | `SentEnum.H4P_card` | `Reindexing.lean` |
| B.14.: minden aritmetikus függvény hiperaritmetikus (a H5-ből kapott formátum és a 14(b) együtt) | `hyperarithmetic_of_arithmetic` | `Hyp1.lean` |
| B.15., C.3.: W és O Π¹₁-teljes (Π¹₁-nehéz és Π¹₁-beli) | `pi11_complete_W`, `pi11_complete_O` | `Hyp3.lean`, `Pi11Complete.lean` |

### A definíciós választások egyenértékűsége a tankönyvi alakkal (C.2., C.3.)

| Állítás | Lean | Fájl |
| --- | --- | --- |
| Kleene normálforma-tétele: a normálalakos Σ¹₁ = Σ¹₁-formulával definiálható (halmazra és viselkedéshalmazra) | `Normal.kleene_normal_form`, `Normal.kleene_normal_form_cl` | `NormalForm2.lean` |
| Suslin–Kleene: f gráfja Δ¹₁ ⇔ f ≤_T H(a) valamely a ∈ O-ra | `Hyper.suslin_kleene` | `Hyperarithmetic5.lean` |
| Σ¹₁-korlátossági tétel | `Hyper.boundedness` | `Hyperarithmetic3.lean` |
| A projekt PA-kalkulusa és a tankönyvi Hilbert-PA ugyanazokat a mondatokat bizonyítja | `PAEquiv.pa_equivalence` | `PAEquiv5.lean` |

### 16–22. tétel (3.4–3.6. pont; pontos állítások: B.16–B.22.)

| A cikkben | Tartalom | Lean |
| --- | --- | --- |
| 16. tétel | A kérdező bíró az emlékezet nélküli válaszadóról pontosan azt tudja tesztelni, amit a passzív megfigyelő | `intSurelyVerifiable_iff`, `intLimitVerifiable_iff`, `intEffSurelyVerifiable_iff`, `intEffSurelyRefutable_iff`, `intEffLimitVerifiable_iff`, `int_thm1a` … `int_thm14_iff` |
| 17. tétel | Emlékező válaszadó; a válaszadót újraindító bíró | `memory_invisible`, `memory_global`, `memory_singleton`, `memory_thm2`, `rewind_thm2`; a tétel után `memory_thm1a`, `memory_thm9_limit`, `memory_thm9_refutable`, `memory_thm14_iff`, `memory_thm14_iff_limit` |
| 18. állítás | Orákulumos bíró; (d) Kleene O-ra: `oracle_goes_beyond_chiO`; (e) a 13. állítás y* viselkedésére: `baire_gap_yStar` | `surely_iff_exists_oracle` … `baire_gap_nat` (B táblázat) |
| 19. tétel | Bell-típusú tanúsítás hibátlan játékkal | C táblázat; a (c) pontos alakja: `local_wins_iff` |
| 20. tétel | Ugyanez a megnyert fordulók arányával | E táblázat |
| 21. tétel | Véletlent használó bíró; a teljes 10. következmény: `random_cor10` | D táblázat |
| 22. tétel | A „gép” irány: K és az „x-ből kiszámítható” hipotézis; a tétel után az igaz mondatok sorozata: `Lucas.lucas` | `K_limitVerifiable`, `exists_cone`, `K_not_effLimitVerifiable`, `same_kind`, `effTwoSided_K_iff`, `K_not_effAlmostSure`, `almostSure_asymmetry`, `HighOracle.K_effLimitVerifiableRel_iff`, `HighOracle.K_verifiable_from_halting` |
| B1. táblázat | A 19–20. tételben nem szereplő cellák | `wins_not_surelyVerifiable`, `wins_effLimitVerifiable`, `rateSup_not_surely`, `unguessable_not_surely`, `stochastic_not_surely` |

**Feltételek, amelyeket a formalizálás mutatott ki.** Nyolc feltétel hiányzott a cikk egy korábbi, meg
nem jelent kéziratából; a Lean-állításokkal való összevetés mutatta meg, hogy szükség van rájuk, mert
nélkülük a mondat egy elfajuló esetben hamis. A megjelent 1.0-s változat mind a nyolcat kimondja.

| Állítás | Feltétel | Hol áll a megjelent cikkben | Miért kell |
| --- | --- | --- | --- |
| 4(c) tétel, 10. következmény, KK_f | f csak 0 és 1 értéket vesz fel | A.1. | különben KK_f üres |
| 12. állítás, H4 | a mondatok felsorolása ismétlés nélküli | A.1. | ismétlésnél véges szelet nem mutatja meg, hogy egy mondatot sosem állít |
| 18(c) állítás, utolsó mondat | H-ban semmi sem számítható ki x-ből | B.18. (c) | a „minden gépet kizár” önmagában kevés: H = {x} egy nem kiszámítható 0–1 sorozatra |
| 19. és 20. tétel | véges sok kérdés és válasz | A.7. | végtelen sokra a 19(a) következtetése elromolhat |
| 19(c) tétel | minden kérdést megnyer valamelyik táblázat | B.19. (c) | `local_wins_iff` (pontos alak), `local_wins_fails` (ellenpélda) |
| 19(d) tétel | legalább két kérdés | B.19. (d) | `unguessable_one_question` (ellenpélda) |
| 20(e) tétel, tagadó részek | egy forduló megnyerhető és el is veszíthető | B.20. (e) | különben az arány állandó |
| 21(e) tétel | az egyes kérdések választása is esemény | A.6. | `MeasurableRule` az `exists_passive`-ban |

### Pontszámok a Lean-kommentekben

A Lean-fájlok kommentjei korábbi, meg nem jelent kéziratok számozását követik; az állítások száma (1–22.)
ugyanaz. A megfelelő helyek a megjelent változatban:

| A kommentekben | Tartalom | Megjelent cikk: eredmény | Megjelent cikk: pontos állítás |
| --- | --- | --- | --- |
| 2.2., 2.3. | a modell, a K hipotézis | 2.1. | A.1. |
| 2.4. | tesztelési fogalmak | 2.2. | A.3. |
| 2.5. | Π⁰₁-osztályok; a rögzített univerzális gép (`ChaitinOptimal.lean`) | 2.3. | A.5.; B.3. |
| 3., 3.1–3.6. | 1–6. tétel | 3.1. | B.1–B.6. |
| 4.1–4.3. | 7–12. állítás | 3.2. | B.7–B.12. |
| 4.4. | 13–15. állítás, tanúsítványok | 3.3. | B.13–B.15. |
| 5.3., első irány; 4.5. a `GameCore.lean`-ben | 16–17. tétel | 3.4. | B.16–B.17. |
| 5.3., második irány; 4.6. | 18. állítás | 3.4. | B.18. |
| 5.3., harmadik irány; 4.7. | 19–20. tétel | 3.5. | B.19–B.20. |
| 4.5. és 5.8. a `RandomJudge.lean`-ben és a `RandomInteractive.lean`-ben; 4.8. | 21. tétel | 3.6. | B.21. |
| 5.8. a `BellStat.lean`-ben és a `BellStatRandom.lean`-ben | 20. tétel | 3.5. | B.20. |
| `MachineSide.lean`, `HighOracle.lean`, `Lucas.lean` (pontszám nélkül) | 22. tétel | 3.6. | B.22. |
| 14(a) a `Prop13.lean`-ben, a `Hyp1.lean`-ben és a `Reindexing.lean`-ben | aritmetikus f tanúsítása | 3.3. | B.14., az (a) bizonyításában |
| „a 14(b) megfordítása” | hiperaritmetikus f tanúsítása | 3.3. | B.14., 14(a) tétel |
| 2. táblázat | a négy hipotézis | 4. táblázat | B.12. |
| 3. táblázat | mit ellenőrizhet a bíró | – | B1. táblázat |
| A1. táblázat | a Lean-megfelelők | – | C.1. |
| B.10. függelék | a kockát dobó ellenőr | – | E.10. |

### 16–19. állítás: kérdező bíró, orákulum, elkülönített eszközök (3.4–3.5. pont)

Minden sor címkéje „helyes” (gépileg bizonyított); az utolsó oszlop azt adja hozzá, amit az
irodalomkeresés talált. A „nem találtunk előzményt” csak ennyit jelent: nem tudjuk, új-e.

**A. Interaktív megfigyelés** (B.16–B.17.; `Interactive.lean`). A bíró minden kérdést az eddigi átirat alapján
választ. Az emlékezet nélküli válaszadó σ : ℕ → α; az emlékező az összes eddigi kérdés listájára
válaszol.

| Tartalom | Lean | Irodalom |
| --- | --- | --- |
| Emlékezet nélküli válaszadó: az alkalmazkodó kérdezés pontosan azt igazolja vagy cáfolja, amit a passzív megfigyelés, biztosan és határértékben, tetszőleges és kiszámítható bíróra is | `intSurelyVerifiable_iff`, `intLimitVerifiable_iff`, `intEffSurelyVerifiable_iff`, `intEffSurelyRefutable_iff`, `intEffLimitVerifiable_iff` | ismert eredmény változata: Kelly (1996), 14.9. állítás, 367–368. o. (kísérletező és passzív vizsgálat) |
| Az 1., 2., 9., 14. tétel és a 10. következmény interaktív bíróra | `int_thm1a`, `int_thm1b`, `int_thm2`, `int_thm9`, `int_cor10`, `int_cor10_singleton`, `int_thm14_iff` | az előző sor következményei |
| Emlékező válaszadó: a bíró a válaszadóról pontosan azt tesztelheti, ami a hozzá érkező válaszsorozatról passzívan tesztelhető | `memory_surely_iff`, `memory_limit_iff`, `memory_effSurely_iff`, `memory_effLimit_iff` | nem találtunk előzményt; elemi |
| Emlékezettel a válaszadó egészének kiszámíthatósága a végtelen átiratból sem látszik | `memory_invisible`, `memory_global` | nem találtunk előzményt; elemi |
| Igen–nem válaszokra az 1(a), a 2. és a 9. tétel emlékezettel; a 14. tétel emlékezettel, biztos cáfolásra; ha a bíró nem indíthatja újra a válaszadót, egyetlen válaszadót sem tud kijelölni, kiszámíthatót sem; a 2. tétel olyan bíróra, aki a válaszadót újraindíthatja | `memory_thm1a`, `memory_thm2`, `memory_thm9_limit`, `memory_thm9_refutable`, `memory_thm14_iff`, `memory_singleton`, `rewind_thm2` | nem találtunk előzményt |

**B. A topologikus és az effektív tesztelhetőség közötti rés** (B.18.; `Oracle.lean`, `OracleThm14.lean`).
A bíró egy x orákulumot használhat.

| Tartalom | Lean | Irodalom |
| --- | --- | --- |
| Valamely módszerrel tesztelhető ⇔ valamely orákulumra relatíve effektíven tesztelhető | `surely_iff_exists_oracle`, `refutable_iff_exists_oracle`, `limit_iff_exists_oracle`, `isOpen_iff_exists_oracle` | ismert: Moschovakis (2009), 3E.4. tétel |
| A 2. tétel minden orákulumra igaz, és egy szinttel feljebb az „x-ből nem kiszámítható” hipotézisre is | `thm2_every_oracle`, `thm2_relativized` | a 2. tétel relativizálása |
| Igen–nem válaszokra {χ} pontosan akkor cáfolható biztosan (és ugyanígy: igazolható határértékben) x-bíróval, ha χ ≤_T x | `singleton_refutable_iff`, `singleton_limit_iff` | ismert: az izolált elemről szóló eredmény relativizált alakja (Cenzer 1999) |
| A 9. tétel x-re relatíve | `thm9_rel_refutable`, `thm9_rel_limit` | a 9. tétel relativizálása |
| A 14. tétel x-re relatíve: pontosan az x-ben hiperaritmetikus függvények tanúsíthatók | `thm14_rel_iff`, `hyperarithmeticIn_of_format`, `format_of_hyperarithmeticIn` | ismert: Moschovakis (2009), 4A.8 és 3I.2; Kihara, Marcone & Pauly (2020), Corollary 3.4 |
| Alkalmas bíró számára minden függvény tanúsítható; a 15. következmény (O) orákulummal nem marad meg | `every_function_certifiable`, `oracle_goes_beyond`, `oracle_goes_beyond_chiO` | az előző sor következménye |
| ℕ^ℕ-ben a χ ≤_T x egyenértékűség kiszámítható x-re nem igaz; a biztos cáfolás felső korlátja: „x-ben hiperaritmetikus” | `baire_singleton`, `baire_gap`, `baire_gap_nat` | ismert: Moschovakis (2009), 3E.16 |

**C. Bell-típusú feltevések** (B.19.; `Bell.lean`, `BellRandom.lean`). Elkülönített eszközök fordulónként
válaszolnak; a lokális modell a múlthoz egy választáblázatot rendel. „Kitalálhatatlan” bemenet:
minden kiszámítható tippelő szabály legalább egyszer eltalálja.

| Tartalom | Lean | Irodalom |
| --- | --- | --- |
| Ha elkülönített eszközök egy tökéletes lokális táblázat nélküli játék minden fordulóját megnyerik kitalálhatatlan bemeneteken, akkor nem gépek (determinisztikus következtetés) | `certifies_nonmachine`, `chsh_certifies`, `ghz_certifies` | Bendersky és mtsai (2016, 2017) szellemében; ezt az alakot nem találtuk |
| Olyan játékokra, ahol a vesztő kérdés szabadon választható (CHSH, GHZ), a bemenetre tett feltevés pontos: z-n pontosan akkor nyer minden fordulót lokális gép, ha z nem kitalálhatatlan | `localMachine_iff`, `chsh_iff`, `ghz_iff` | a „kiskapu” iránya ismert (Bendersky és mtsai 2016); az egyenértékűségre nem találtunk előzményt |
| Az elkülönítés szükséges; amit tanúsítunk, az a nem-gépiség, nem a nem-lokalitás | `nonlocal_machine_wins`, `local_nonmachine_wins` | elemi |
| Legalább két kérdés esetén a kitalálhatatlan bemenet nem kiszámítható, és a feltevés határértékben sem tesztelhető | `unguessable_not_computable`, `unguessable_not_limitVerifiable` | nem találtunk előzményt |
| „Minden fordulót megnyernek”: csak cáfolható, véglegesen sosem igazolható | `wins_refutable`, `wins_not_surelyVerifiable` | elemi |
| Ha minden kérdés valószínűsége pozitív, a független véletlen bemenet 1 valószínűséggel kitalálhatatlan; egy előre rögzített lokális modell, akár gép, akár nem, 1 valószínűséggel veszít | `unguessable_ae`, `certifies_ae`, `fixed_model_loses_ae` | a szokásos Bell-érv |
| Minden fordulóban ugyanaz az eloszlás kell: ha valamelyik kérdés valószínűsége elég gyorsan csökken, a mindig ezt tippelő szabály pozitív valószínűséggel sohasem talál, tehát a kitalálhatatlanság 1 valószínűséggel már nem igaz | `b19_never_hits`, `b19_common_law_needed` | elemi |

### 20. és 21. tétel: a zajtűrő Bell-tanúsítás és a véletlent használó bíró (3.5–3.6. pont)

Két kérdés, amelyet a cikk egy korábbi kézirata nyitva hagyott. Itt is minden sor gépileg bizonyított, és a
„nem találtunk előzményt” nem jelenti, hogy az állítás új.

**D. A véletlent használó bíró** (21. tétel, B.21.; `RandomJudge.lean`, `RandomInteractive.lean`). A bíró érmét dob;
minden ítélete esemény. „Kétoldali p-igazolás”: H-n a bíró legalább p, H-n kívül legfeljebb 1 − p
valószínűséggel állapodik meg az „igen”-nél. „Egyoldali”: H-n kívül 0 valószínűséggel.

| Tartalom | Lean | Irodalom |
| --- | --- | --- |
| Fő lépés: minden véletlent használó bíróra és minden c küszöbre az „a bíró c-nél nagyobb valószínűséggel megállapodik az igennél” hipotézis véletlen *nélkül* is igazolható határértékben; racionális c-re effektíven is | `cutpoint_limitVerifiable`, `cutpoint_eff` | a topologikus rész véges automatákra ismert: Chadha, Sistla & Viswanathan (2011), Lemma 3.2; tetszőleges és kiszámítható bíróra nem találtunk előzményt |
| p > 1/2 (kétoldali), p > 0 (egyoldali) vagy bármilyen valószínűségi rés mellett a véletlen semmit sem ad hozzá | `twoSided_iff`, `effTwoSided_iff`, `oneSided_iff`, `effOneSided_iff`, `gap_iff`, `effGap_iff` | Pitt (1989) szellemében; ebben az alakban nem találtunk előzményt |
| A „nem gép” kétoldalúan pontosan p ≤ 1/2-re p-igazolható, tetszőleges és kiszámítható bíróval egyaránt, és p ≤ 1/2-re egyetlen érmedobás *minden* hipotézist igazol; egyoldalúan sosem | `twoSided_notK_iff`, `effTwoSided_notK_iff`, `twoSided_trivial`, `oneSided_notK` | nem találtunk előzményt |
| Ami mégis lehetségessé válik: egy kiszámítható bíró pontosan a nem-gépeken állapodik meg 1 valószínűséggel az „igen”-nél; általában az 1 valószínűségű igazolás = Π⁰₃ | `almostSure_notK`, `almostSure_iff`, `effAlmostSure_iff` | Π⁰₃ Kelly (1996) fokozatos igazolásának is az osztálya; az érmét dobó bíróra nem találtunk előzményt |
| A 9. és a 14. tétel, valamint a 10. következmény ({χ} nem igazolható) p > 1/2-re megmarad; a 9. tétel p ≤ 1/2-re és 1 valószínűségű igazolásra megdől | `random_thm9`, `random_thm14_iff`, `random_cor10_singleton`, `thm9_fails_half`, `thm9_fails_almostSure` | az előző sorok következményei |
| A 16. tétel megmarad (megszámlálható válaszhalmaz, mérhető kérdezési szabály): a kérdező, véletlent használó bíró helyettesíthető passzívval, ugyanazzal a „megállapodik” eseménnyel | `exists_passive`, `intGap_iff`, `intEffGap_iff`, `int_random_notK` | nem találtunk előzményt; elemi |
| Ha az ítéletek nem események, a „megállapodik az igennél” nem feltétlenül Borel-esemény | `settles_not_measurable` | elemi |

**E. Zajtűrő, statisztikai Bell-tanúsítás** (20. tétel, B.20.; `BellStat.lean`, `BellStatRandom.lean`). c(G, ν) a
klasszikus érték: egy táblázat legnagyobb várható nyerése (egyenletes kérdésekkel a CHSH-nál és a
GHZ-nél 3/4). A bemenet „ν-sztochasztikus”, ha minden kiszámítható szabály, amely a következő
fordulóra egy kérdés*halmazt* nevez meg, o(n) hibával legalább a várható számú találatot éri el.

| Tartalom | Lean | Irodalom |
| --- | --- | --- |
| ν-sztochasztikus bemeneten az a lokális modell, amelynek nyerési aránya felső határértékben meghaladja c(G, ν)-t, nem kiszámítható; minden egyes futásra igaz | `certify_stat`, `chsh_certify_stat` | Bendersky és mtsai (2016) szellemében; ezt az alakot nem találtuk |
| Pontos feltétel egyenletes kérdésű CHSH-ra és GHZ-re: z-n pontosan akkor lépi túl valamely kiszámítható lokális modell a 3/4-et, ha z nem sztochasztikus | `chsh_stat_iff`, `ghz_stat_iff`, `stat_iff_uniform` | nem találtunk előzményt |
| Az egyenértékűség *csak* az egyenletes eloszlásra igaz; minden ν-re, a fenti játékokban, pontos feltétel az egyetlen kérdést megnevező szabály, amelynél a találati arány alsó határértéke a legkisebb súly alatt van | `stat_iff_only_uniform`, `stat_iff_guess`, `value_critical` | nem találtunk előzményt |
| ν szerinti független sorsolás 1 valószínűséggel ν-sztochasztikus, így 1 valószínűséggel egyetlen kiszámítható modell sem lépi túl c(G, ν)-t | `stochastic_ae`, `certifies_stat_ae` | a nagy számok törvénye megszámlálhatóan sok szabályra; szokásos módszer |
| Előre rögzített lokális modell, akár gép, akár nem, n forduló után legfeljebb exp(−ε²n/4) valószínűséggel haladja meg ε-nal c(G, ν)-t | `fixed_model_tail`, `fixed_model_stat_ae` | ismert típusú becslés: Gill (2003), Bierhorst (2014) |
| Az ár: ha egyik kérdés súlya sem 1, a sztochasztikus bemenet nem kiszámítható, és a feltevés határértékben sem igazolható | `stochastic_not_computable`, `stochastic_not_limitVerifiable` | rokon: Ki & Linton (1994); ebben az alakban nem találtunk előzményt |
| „Az arány tartósan c fölött van” (alsó határérték, c racionális) határértékben igazolható, de 0 ≤ c < 1-re határértékben nem cáfolható, és biztosan sem nem igazolható, sem nem cáfolható; a „minden fordulót megnyernek” biztosan cáfolható, ezért határértékben is igazolható | `rate_effLimitVerifiable`, `rate_not_limitRefutable`, `rate_not_surely`, `wins_refutable`, `wins_effLimitVerifiable` | elemi |

### 22. tétel: „a válaszadó gép” (3.6. pont; B.22.)

A 2. tétel a ¬K hipotézisről szól: „a válaszadó nem gép”. Ez a rész magáról K-ról szól, és arról,
hogyan viszonyulnak az eredmények Kellyhez (1996); a fejezetszámok a könyv saját számai (a bevezetés
az 1. fejezet). Minden sor gépileg bizonyított, és a „nem találtunk előzményt” nem jelenti, hogy az
állítás új. Fájlok: `MachineSide.lean`, `Gradual.lean`, `Lucas.lean`, `HighOracle.lean`.

| Tartalom | Lean | Irodalom |
| --- | --- | --- |
| K-t valamely módszer igazolja határértékben | `K_limitVerifiable` | ismert: Kelly (1996), 3.5. példa, 55–57. o. |
| Az a kiszámítható módszer, amely minden gépen megállapodik az „igen”-nél, egy véges sorozat minden folytatásán „igen”-t mond; így az effektíven határértékben igazolható, minden gépet tartalmazó hipotézis egy teljes kúpot tartalmaz | `exists_cone`, `cone_of_effLimitVerifiable` | ismert eredmény változata: effektív Baire-féle kategóriatétel (használja pl. Brendle és mtsai 2014, 9. o.) |
| Kiszámítható módszer K-t határértékben sem igazolja | `K_not_effLimitVerifiable` | ismert: következik Kelly (1996) 7.12. állításából, 175. o.; itt közvetlen bizonyítással |
| Az a bíró, aki az x orákulumot használhatja, határértékben sem azt nem tudja igazolni, hogy a válaszadó x-ből kiszámítható, sem azt, hogy nem | `same_kind` | a fentiek és a 2. tétel relativizálása |
| Kiszámítható, érmét dobó bíró K-t csak p ≤ 1/2-re p-igazolja, és 1 valószínűséggel sem igazolja; ¬K-t viszont 1 valószínűséggel igazolja | `effTwoSided_K_iff`, `K_not_effAlmostSure`, `almostSure_asymmetry` | K ∈ Σ⁰₃ ∖ Π⁰₃ ismert: Kelly (1996), 7.12. állítás; az érmedobásos olvasat a miénk |
| Fokozatos igazolás ([0, 1]-beli bizonyossági fokok, amelyek pontosan akkor tartanak 1-hez, ha a hipotézis igaz) = 1 valószínűségű igazolás érmét dobó bíróval, tetszőleges és kiszámítható bíróra egyaránt | `gradual_iff_almostSure`, `effGradual_iff_almostSure` | a fokozatos = Π⁰₃ ismert: Kelly (1996), 4.22. (113. o.) és 7.9(c) állítás (170. o.); a kapcsolatra nem találtunk előzményt |
| Lucas hipotézise igen–nem válaszokkal, {χ_TA}: effektíven cáfolható határértékben, effektíven biztosan nem cáfolható, effektíven határértékben nem igazolható | `lucas` | ismert: Kelly (1996), 7.13., 7.15., 7.18. állítás, 177–180. o. |
| Az x orákulumú bíró pontosan akkor igazolja K-t határértékben, ha x magas fokú (x′ ≥_T ∅″); a megállási probléma elég | `K_effLimitVerifiableRel_iff`, `K_verifiable_from_halting` | nem találtunk előzményt; rokon: Jockusch (1972), ahogy Kjos-Hanssen, Stephan & Terwijn (2017) 13. tétele idézi |

### A játék véges magja

A cikkhez tartozó [„Ember vagy gép?”](https://describability.netlify.app/?lang=hu) játék 14 éjszakán az állítások véges eseteit mutatja. A véges
számítások a `GameDefs.lean`-ben vannak definiálva; a `GameCore.lean` bizonyítja, mit jelentenek, és
összeköti őket a cikkel (például `coin_dTV`: a 4. éjszaka egész számos számítása a 6. tétel `dTV`
távolsága). A `lake exe gamecore` ugyanezeknek a definícióknak az értékeit írja ki; ezt tárolja a
`game/game-core.json`, és a CI összeveti a kettőt. A tételeket a kernel ellenőrzi, a JSON helyessége
a Lean fordítóján is múlik. Az éjszakák táblázata a `REPORT.md`-ben van (tizenhetedik kör).

### Az eredmények eredete

| A cikk állítása | Lean-tétel | Eredet |
| --- | --- | --- |
| 10. következmény, egyelemű eset | `CantorSpace.cor10`, `CantorSpace.cor10_singleton` | Kelly & Schulte (1995), Lemma 7.B.4 |
| 13. állítás (igazság + legkisebb tanúk, Π⁰₁-szingleton) | `prop13_singleton`, `prop13_refutable`, `prop13_excludes` | Kelly & Schulte (1995), Lemma 7.C.5–7.C.6; a szerzők Hilbert és Bernays klasszikus eredményére vezetik vissza (30. o.), és a bizonyításban Hinman (1978, 4.3. tétel) kifejtését követik; itt az aritmetika mondataira és a Tarski-féle igazságfeltételekre fogalmazva |
| 14(b) tétel, egyelemű aritmetikus eset | `thm14b` | Kelly & Schulte (1995), Lemma 9.2 |
| 14. tétel, teljes jellemzés | `thm14_converse`, `thm14_iff` | ismert: Monin & Patey (2019); Kihara, Marcone & Pauly (2020), Corollary 3.3 (Π⁰₁-szingleton eleme hiperaritmetikus) |
| B.9., korlátlan válaszok | `unbounded_counterexample` | összhangban Kelly & Schulte (1995), Theorem 5.1 (végtelen megfigyelési ábécé) |
| 9. tétel | `CantorSpace.thm9_limit`, `thm9_refutable` | Kreisel (1959) megfigyelésének következménye (megszámlálható Π⁰₁-osztálynak van kiszámítható eleme; Cenzer 1999); a nem egyelemű mechanizmus-hipotézisekre való alkalmazás a cikké |
| 1–6. tétel | lásd a cikk D.1. pontját | ismert eredmények alkalmazásai vagy elemiek |
| 16–17. tétel, interaktív megfigyelés | `intSurelyVerifiable_iff` … `int_thm14_iff`, `memory_surely_iff` … `memory_thm14_iff`, `rewind_thm2` | 16. tétel: Kelly (1996) 14.9. állításának változata; 17. tétel: a cikk D.1. pontja szerint a (c) rész rokona megvan Kelly (1996) 14. fejezetében, a pontos állításokra nem találtunk előzményt; a kérdésfelvetés Turing (1950), Block (1981), Kelly (1996) és Angluin (1988) nyomán |
| 18(a) állítás, topologikus = orákulumra relatíve effektív | `surely_iff_exists_oracle`, `limit_iff_exists_oracle` | ismert: Moschovakis (2009), 3E.4. tétel |
| 18(c), (e) állítás, egyetlen viselkedés orákulumigénye | `singleton_refutable_iff`, `singleton_limit_iff`, `baire_singleton`, `baire_gap` | ismert: az izolált elemről szóló eredmény relativizálva (Cenzer 1999); Moschovakis (2009), 3E.16, 4A.8 |
| 18(d) állítás, 14. tétel orákulumra relatíve | `thm14_rel_iff` | ismert: Moschovakis (2009), 4A.8 és 3I.2; Kihara, Marcone & Pauly (2020), Corollary 3.4 |
| 19(a) tétel, Bell-típusú tanúsítás | `certifies_nonmachine`, `chsh_certifies`, `ghz_certifies`, `certifies_ae` | gépileg bizonyított; rokon Bendersky és mtsai (2016, 2017) eredményeivel, más feltevések mellett |
| 19(b) tétel, a bemenetre tett feltevés pontos alakja | `localMachine_iff`, `chsh_iff`, `ghz_iff` | gépileg bizonyított; az egyik irány Bendersky és mtsai (2016) kiszámíthatósági kiskapuja; az egyenértékűségre nem találtunk előzményt, nem tudjuk, új-e |
| 21(a), (b) tétel, véletlent használó bíró | `cutpoint_limitVerifiable`, `cutpoint_eff`, `twoSided_iff`, `effTwoSided_iff`, `twoSided_notK_iff` | gépileg bizonyított; véges automatákra a topologikus rész Chadha, Sistla & Viswanathan (2011) 3.2. lemmája; rokon Pitt (1989); az általános és az effektív alakra nem találtunk előzményt, nem tudjuk, új-e |
| 21(c) tétel, igazolás 1 valószínűséggel | `almostSure_iff`, `effAlmostSure_iff`, `almostSure_notK` | gépileg bizonyított; a Π⁰₃ osztály és K ∈ Σ⁰₃ megvan Kellynél (1996, 4.22., 7.9(c), 7.12. állítás); az érmét dobó bíróra nem találtunk előzményt, nem tudjuk, új-e |
| 22. tétel (K, {χ_TA}, magas orákulumok); fokozatos igazolás (B.21.) | `MachineSide.lean`, `Gradual.lean`, `Lucas.lean`, `HighOracle.lean` | lásd a „22. tétel” alatti táblázatot |
| 20(a), (c) tétel, statisztikai Bell-tanúsítás | `certify_stat`, `certifies_stat_ae` | gépileg bizonyított; rokon Bendersky és mtsai (2016); az egyetlen rögzített modellre vonatkozó becslés (`fixed_model_tail`) ismert típusú (Gill 2003; Bierhorst 2014) |
| 20(b) tétel, a bemenetre tett feltevés pontos alakja, statisztikai | `chsh_stat_iff`, `ghz_stat_iff`, `stat_iff_only_uniform` | gépileg bizonyított; nem találtunk előzményt, nem tudjuk, új-e |

A matematikai eredmények túlnyomó része ismert, vagy ismert eredmények változata. A cikk saját
hozzájárulása (tudomásunk szerint): a H1–H4 mechanizmus-hipotézisek besorolása (12. állítás),
a 9. tétel alkalmazása nem egyelemű hipotézisekre, a tanúsítási formátum fogalma, valamint két
értelmező következtetés: a tesztelhetőségi dilemma és az, hogy a reflexió eredménye tanúsítható,
a forrása (Kleene O felismerése) nem. Ez a tárhely az összes számozott állítás gépi ellenőrzése,
nem új matematikai tételek gyűjteménye.

### Példa: így néz ki egy kimondott tétel

```lean
/-- A cikkben: 9. tétel, második állítás. -/
theorem thm9_refutable {H : Set Cantor} (hH : EffSurelyRefutable H) (hne : H.Nonempty)
    (hK : ExcludesMachines H) : Cardinal.mk H = Cardinal.continuum

/-- A cikkben: 14. tétel (b), első állítás. -/
theorem thm14b {α : Type*} [Primcodable α] {f : ℕ → ℕ} (hf : ¬ Hyperarithmetic f) :
    ¬ ∃ (Φ : List α → ℕ → Option ℕ) (H : Set (ℕ → α)), CertFormat f Φ H ∧ Sigma11Cl H
```

Minden tétel fölött komment mondja meg, hogy a cikk melyik állításának felel meg, és miben tér
el tőle a formalizálás. A segédlemmák fölött egysoros „Segédlemma …” komment áll.

---

## 3. Hogyan

### Az alapfogalmak Leanben

- **Viselkedés.** `Cantor := ℕ → Bool`, tanúsítványokkal `ℕ → α` (`α` kódolható típus).
- **Kezdőszelet.** `pref ω n`, `prefN y n`, véges lista.
- **Módszer.** `M : List Bool → Bool`. Az effektív fogalmakban `Computable M`, a Mathlib
  kiszámíthatósági elmélete szerint (parciálisan rekurzív függvények).
- **K.** `{ω | Computable ω}`.
- **Π⁰₁-osztály.** `{ω | ∀ n, B (ω↾n) = true}`, ahol B kiszámítható.
- **Törvény.** Valószínűségi mérték a Cantor-téren. A szabályos érme a Bernoulli(1/2)
  végtelen szorzata (`coin half`).
- **Turing-funkcionál.** Kiszámítható `Φ : List α → ℕ → Option ℕ`. Φ^y(n) az első olyan
  kezdőszeleten kapott érték, amelyen Φ definiált (`Outputs`).
- **Tanúsítási formátum.** `CertFormat f Φ H`: Φ kiszámítható, H nem üres, és minden y ∈ H-ra
  Φ^y = f.

### A nehezebb részek

A Mathlibben nincs aritmetizálás, nincs PA, és nincs hiperaritmetikus elmélet. Ezeket a
szükséges mértékig a projekt építi fel.

- **Gödel-számozás** (`Godel.lean`). Az aritmetika nyelvének kölcsönösen egyértelmű kódolása
  (`Formula ≃ ℕ`). A helyettesítés, a zártság és az atomi igazság primitív rekurzív.
- **Aritmetizálás** (`Arith.lean`, `Sigma1.lean`, `Lemma11.lean`).
  - Gödel β-függvényével minden primitív rekurzív függvény gráfja definiálható, Σ₁-alakban
    is (∃w δ, δ korlátos formula).
  - Ebből a megállás kifejezhető Π₁/Σ₁-mondattal. Így bizonyítható, hogy χ_TA nem
    kiszámítható, és a 11. lemma, előbb egy konkrét, majd tetszőleges kiszámítható
    Π₁-felsorolásra (`Enumerations.lean`).
  - Tarski definiálhatatlansági tétele a diagonális függvény reprezentálásával
    (`Undefinability.lean`).
- **Átindexelés** (`Reindexing.lean`). A cikk σ-felsorolásos, számba kódolt páros
  ábrázolása és a formulakódos ábrázolás között kiszámítható átindexelés viszi át a
  kezdőszeleteket; így a cáfoló módszerek és a Turing-funkcionálok is átvihetők.
- **Peano-aritmetika** (`PA1–PA3.lean`).
  - Egyoldalú szekvent-kalkulus primitív rekurzív bizonyításellenőrzéssel.
  - Helyesség (`prov_sound`), Δ₀- és Σ₁-teljesség.
  - Erre épül a Rosser-mondat, és ezzel a H4 sor „minden gépet kizár” cellája.
- **4(b) tétel** (`Thm4bc.lean`). Sacks többségi szavazásos bizonyítása.
  - Sűrűségi lemma a mérték külső regularitásából: pozitív mértékű halmaznak van olyan
    cilindere, amelyben relatív mértéke > 1/2.
  - x(n) ezután kereséssel kiszámítható.
- **14(b) tétel** (`Hyp1.lean`). A cikk egy korai kézirata Kreisel bázistételét használta; a
  megjelent változat ugyanazt a közvetlen Σ¹₁-érvet használja, mint a formalizálás
  (`hyperarithmetic_of_format`), a Suslin–Kleene-tétellel együtt. Mivel Φ^y = f minden y ∈ H-ra, f gráfja és komplementere is közvetlenül Σ¹₁, tehát f
  hiperaritmetikus (Δ¹₁).
- **14(a) tétel és a teljes jellemzés** (`Thm14Converse.lean`). f gráfja Σ¹₁:
  f(n) = m ⇔ ∃z ∀k B((n, m), z↾k). A viselkedés minden n-re egy értéket és hozzá egy z tanút
  hordoz; H = „minden értéknek érvényes tanúja van” Π⁰₁-osztály, nem üres (a valódi értékek a
  tanúikkal), és minden eleme pontosan f-et hordozza.
- **15. következmény** (`Hyp2.lean`, `Hyp3.lean`). A cikk Sacksra (1990) hivatkozva veszi
  át, hogy W és O Π¹₁-teljes, amiből következik, hogy egyik sem Σ¹₁. Itt mindkettő bizonyítva van.
  - Univerzális Σ¹₁ halmaz → átlós halmaz → kiszámítható visszavezetés.
  - W-re a fák Kleene–Brouwer-rendezésével.
  - O-ra a rekurziótétellel: minden fa-csúcshoz egy 3·5^h jelölést építünk, amely pontosan
    akkor van O-ban, ha a csúcs alatti részfa jólfundált.

### Ahol a formális bizonyítás más utat jár

Az állítások ugyanazok; csak néhány bizonyítás közvetlen érvvel helyettesít egy hivatkozott
tételt.

| A cikk hivatkozása | A formalizálásban |
| --- | --- |
| Tarski: az igazság nem definiálható, ezért χ_TA nem kiszámítható (korai kézirat) | visszavezetés a megállási problémára; a megjelent változat (B.13.) is így érvel (a definiálhatatlanság külön is bizonyítva) |
| Tot Π⁰₂-teljessége (H2, 4. oszlop) | közvetlen diagonalizáció a rekurziótétellel |
| Gödel–Rosser (H4) | a Rosser-érv közvetlen alakja |
| de Leeuw–Moore–Shannon–Shapiro / Sacks (4(b)) | Sacks bizonyítása |
| Kreisel bázistétele (14(b), korai kézirat) | a megjelent változat (B.14.) ugyanazt a közvetlen Σ¹₁-érvet használja, mint a formalizálás (`hyperarithmetic_of_format`), a Suslin–Kleene-tétellel együtt |
| Sacks: W és O Π¹₁-teljes (15) | teljes bizonyítás (`pi11_complete_W`, `pi11_complete_O`) |

---

## 4. Eltérések a cikk szövegétől

Ezek modellezési döntések; a jelentés mindegyiket indokolja.

- **Σ¹₁ és hiperaritmetikus.** Σ¹₁ Kleene normálalakjával van definiálva (∃z ∈ ℕ^ℕ ∀k,
  kiszámítható feltétel z↾k-n), a hiperaritmetikus függvény pedig az, amelynek gráfja Δ¹₁.
  A tankönyvi alakkal való egyenértékűségük bizonyított: Kleene normálforma-tétele
  (`NormalForm2.lean`) és a Suslin–Kleene-tétel a felépített hiperaritmetikus hierarchiával
  (`Hyperarithmetic5.lean`).
- **Kolmogorov-bonyolultság.** Három mértékkel is bizonyított: a program kódszámával, a kód
  bithosszával, és tetszőleges additívan optimális gépen mért programhosszal
  (`ChaitinOptimal.lean`). Az utolsó a szokásos fogalom; az első kettőről nem állítjuk, hogy konstans
  erejéig megegyezik vele. A formális rendszert absztraktan modellezzük: helyes, kiszámítható felsorolása
  a „KC(x) > m” tételeinek.
- **Π₁-mondatok.** ∀x δ alakúak (δ korlátos). A kvantorblokkok erre összevonhatók
  (`pi1_block`), és az eredmények tetszőleges kiszámítható felsorolásra érvényesek
  (`Enumerations.lean`).
- **KK_f.** Egyetlen nem kiszámítható sorozat képviseli, ahogy a cikk 4(c) bizonyítása is teszi.
- **PA.** Egyoldalú szekvent-kalkulus; a tankönyvi Hilbert-stílusú PA-val egyenértékű
  (`PAEquiv.pa_equivalence`). Az eredményekhez csak a helyesség és a Σ₁-teljesség kell.
- **Indexelés.** A fő fájlokban H4 és H5 a formulakódokon indexelt (nem-mondat kódra a válasz
  rögzített); a cikk σ-felsorolásos, számba kódolt páros ábrázolására való átvitel bizonyítva van
  (`Reindexing.lean`).
- **Turing-funkcionál.** Use-elvű, kezdőszeletes definíció (a Mathlib
  `RecursiveIn` fogalmát nem használjuk). Kiszámíthatóság: a Mathlib `Computable` fogalma, a Church–Turing-tézis alapján.
- **Interaktív bíró.** Egy `q : List (ℕ × α) → ℕ` kérdezési szabály és egy `M` ítélet az
  átiratokon. Emlékező válaszadónál a „gép” jelentheti a válaszadó egészét vagy az ennek a bírónak
  adott válaszait; mindkét olvasat szerepel (`memory_global`, `memory_thm2`).
- **Orákulum.** A g ≤_T x definíciója use-elvű normálalak (`RecFn`); ℕ → ℕ függvényekre
  definíció szerint a hiperaritmetikus hierarchiánál használt fogalom (`recFn_iff_recIn`). Az
  „x-ben hiperaritmetikus” definíciója: Δ¹₁(x).
- **Bell-típusú feltevések.** Az elkülönítés, a kitalálhatatlan bemenet és a minden fordulóban
  nyerés a tételek explicit hipotézise, nem axióma.
- **Véletlent használó bíró.** Érmesorozatokhoz bírót rendelő leképezés, amelynek ítéletei események
  (`MeasurableJudge`); az effektív változatban egyetlen program számítja ki az ítéletet az átiratból
  és az érmesorozatból. Az „1 valószínűséggel igazolja” nem ad korlátot a H-n kívüli hibára.
- **Sztochasztikus bemenet.** A hibát az *összes* forduló számával osztjuk, nem a kiválasztottakéval,
  mint Church (1940). A nyerési arányra csak ez hat, és a jellemzés erre van bizonyítva. A két
  fogalom viszonya nincs formalizálva.
- **Programindexek.** A Mathlib `Code` kódolása szerintiek (W, O, a 15. következményben); az
  állítások erre a számozásra szólnak.

## 5. Ami nincs formalizálva

Az alábbiak kivételével a dokumentáció minden matematikai állítása gépileg bizonyított, a
definíciós választások tankönyvi alakkal való egyenértékűsége is (orákulum nélkül). Nincs
formalizálva:

- **Az 5. tétel melletti megjegyzés ZFC-modellekről** (Hamkins–Linetsky–Reitz). A cikk is csak
  hivatkozik rá; formalizálásához ZFC-modellelmélet kellene, ami a Mathlibben nincs meg.
- **Orákulumos Turing-gépek (és a Mathlib `RecursiveIn` fogalma) ↔ use-elvű funkcionál, `Code` ↔ Turing-gép.** Standard
  modellválasztás, a cikk A.1. pontja is a Church–Turing-tézisre hivatkozik.
- **A relativizált Suslin–Kleene-tétel.** Az „x-ben hiperaritmetikus” a Δ¹₁(x) alakban szerepel; az
  x fölé épített hierarchiával való egyenértékűség csak orákulum nélkül bizonyított
  (`Hyper.suslin_kleene`).
- **Kvantummechanika.** Hogy összefonódott eszközök a GHZ-játékot minden fordulóban megnyerik, a
  CHSH-t pedig nem, az irodalmi hivatkozás (Mermin 1990; Brassard, Broadbent & Tapp 2005).
- **A CHSH kvantumos értéke.** Hogy összefonódott eszközök elérik a cos²(π/8) ≈ 0,854 arányt, és
  többet nem, irodalmi hivatkozás (Tsirelson 1980; Cleve, Høyer, Toner & Watrous 2004). A
  statisztikai tételekhez csak 3/4 fölötti arány kell.
- **A cikk két mellékmegjegyzése.** Hogy a legjobb próba két törvényt legfeljebb (1 + d_TV)/2
  valószínűséggel különböztet meg (a B.6. pont példája), és a 2. tétel tanúkkal ellátott válaszokra
  kimondott alakja (9. táblázat, az „ellenőrizhető tanúk” sora). Az első közismert tény, a második a
  `thm2`-ből következik.
- **Emlékező válaszadó véletlent használó bíróval szemben.** A `RandomInteractive.lean` az emlékezet
  nélküli válaszadót tárgyalja.

---

## 6. Megbízhatóság

**Szabályok, amelyeket a projekt betart:**
- nincs `sorry` és nincs saját axióma;
- minden tétel után `#print axioms` áll, és csak a `propext`, `Classical.choice` és
  `Quot.sound` axióma fordul elő;
- minden tétel fölött komment mondja meg a cikkbeli megfelelőt és az eltérést;
- egyetlen állítás sincs szó nélkül gyengítve.

**Gépi ellenőrzés** (`verification/verify.sh`, egy paranccsal, kb. 5 perc):

| Lépés | Eredmény |
| --- | --- |
| Tiszta újrafordítás | hibátlan |
| Tételek / `#print axioms` / kimenetek | 1508 / 1508 / 1508, fájlonként is egyezik |
| Tiltott kulcsszavak (`sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `opaque`, …) | nincs |
| Axióma-audit a lefordított környezet mind a 4911 `Describability.*` deklarációján (definíciók és generált segédtételek is) | csak a három megengedett |
| Kernel-újrajátszás (`leanchecker`), mind a 63 modul | hibátlan |
| Független külső kernel (`nanoda`, Rust): a teljes függőségi lezárt, 41 869 deklaráció | hibátlan |
| Független specifikáció (`spec-check.sh`): Comparator és `nanoda` a 16 állításán | elfogadva |
| Ugyanott: az állítások szándékosan elrontott változatai | a Comparator mind a 25-öt elutasítja, és mind a 25 bizonyítottan hamis |
| Ugyanott: a 41 definíció és a 16 állítás ürességvizsgálata | nincs lelet |
| Ugyanez a második részre (`Challenge2`, `2b`, `2c`, `3`, `3b`, `4`, `4b`, `5a`, `6a`): 83 állítás | elfogadva; mind a 100 elrontott változat elutasítva és cáfolva |
| A második rész megoldás nélküli állításai | 5, mind üres (bizonyítva): a 15. következmény W-re és O-ra, a 18(d) O-ra, a 22(d) két mondata. További kettő (`spec_3`, `spec_3_data`) kimaradt, mert üres, és egy definíció, amelyet használnak, le sem fordul |
| Ennek a hétnek az új változata a `Challenge6.lean` és a `Challenge6b.lean` fájlban | a definíciók másolatán bizonyítva (`Solution6.lean`, `Solution6b.lean`), 12 elrontott változat elutasítva és cáfolva. A `Challenge6.lean` a beérkezett alakjában nem fordul le, ezért a két fájlon a Comparator nem futott, és az állítások nem számítanak elfogadottnak |

**Tartalmi átnézés.** A gépi ellenőrzés a bizonyítások helyességét garantálja, azt nem, hogy a
Lean-állítás azt mondja, amit a cikk. Ezt három független átnézés vetette össze a cikk szövegével.
Egyik sem talált a cikkénél gyengébb vagy eltérő állítást, ellentmondásos feltételt vagy
triviálisan igaz következtetést. A talált hiányokat (öt számozatlan kijelentés, elavult
kommentek) pótoltuk. A kilencedik körben a dokumentáció bizonyítás nélküli állításait (pl.
„csak átnevezés”, „egy kvantorra vonható össze”, „Π¹₁-teljes”) vagy bizonyítottuk, vagy
átfogalmaztuk. A definíciók nemürességét mintapéldák igazolják: például W ≠ ∅, 2 ∈ O,
H4 ≠ ∅, és a 9. tétel feltételei együtt teljesíthetők. Ezek az átnézések a mai
alakjában kimondott 14(a) tétel, a 16–21. tétel és a K-ról szóló eredmények előtt készültek. A zajtűrő
Bell-tanúsítást, a véletlent használó bírót és a K-ról szóló eredményeket a tizenötödik körben három
külön MI-munkamenet nézte át: mindegyik a kommentek nélküli Lean-állításokat fordította vissza
hétköznapi matematikára, és csak utána vetette össze a dokumentációval. Hamis vagy üresen teljesülő
tételt nem találtak, de két tétel kevesebbet mondott a kommentjénél (az erősebb alak most az
`OracleSupplement.lean`-ben van), és ebben a README-ben több feltétel hiányzott (javítva).

A tizenhatodik körben minden számozott állítást a cikk egy korábbi, meg nem jelent kéziratának szövegével
vetettünk össze. Egy érdemi eltérést találtunk: a 3. tétel más programhosszra volt bizonyítva, mint a
cikké (most már a szokásosra is bizonyítva van). A kéziratból nyolc feltétel hiányzott (fent, a
„Feltételek, amelyeket a formalizálás mutatott ki” alatt), és aminek nem volt saját tétele, az most a
`PaperSupplement.lean`-ben és a `ChaitinOptimal.lean`-ben van.

A tizenkilencedik körben a megjelent 1.0-s változatot vetettük össze a Lean-állításokkal: az angol szöveg
B.1–B.22. és C.1–C.3. pontját a formalizálást készítő MI, valamint egy külön MI-munkamenet, amely az
előbbi megállapításait nem ismerte; egy harmadik MI-munkamenet a magyar szöveget vetette össze az angollal.
A számozott állítások betűzött részeiben nem találtunk érdemi eltérést. A 19. tételhez a B.19. pontban
fűzött valószínűségi változatból hiányzik egy feltétel: a kérdéseket minden fordulóban ugyanabból az
eloszlásból kell sorsolni. Ez és a talált pontatlan mondatok, nagyobbrészt megjegyzésekben és
összefoglalókban, a `REPORT.md`-ben vannak felsorolva (tizenkilencedik kör). A C.1. és a C.3. pont mind a 155
tételnevét fordítóval, a teljes nevén ellenőriztük.

**Melyik modell mit csinált.**

| Munka | Eszköz és modell | Forrás |
| --- | --- | --- |
| a cikk szövege, a feladatleírások | Claude, Claude Opus 5.6 | a szerző közlése |
| a Lean-kód | Claude Code, automatikus modellválasztással: 2026. december 22-én Claude Opus 5.5, december 27. és 30. között Claude Opus 5.6 | a munkamenet naplója |
| az előzmények keresése | Gemini Deep Research, Gemini Helium modell, magas gondolkodási szint | a szerző közlése |
| a független specifikáció 2. változata (`Challenge.lean`, `ambiguities.md`) | GPT-6, Lean-fordító és a tárhely ismerete nélkül | `ambiguities.md` és a szerző közlése |
| a két technikai kiegészítés, amellyel a 2. változat lefordul | Claude Code, Claude Opus 5.6 | a munkamenet naplója |
| hidak, megoldás, ellenpróbák, összevetés | Claude Code, Claude Opus 5.6 | a munkamenet naplója |
| a specifikáció visszafordítása angolra (`review.json`) | a Claude Opus 5.6 külön munkamenete, amely csak a Lean-szöveget látta | a munkamenet naplója |
| a specifikáció köznyelvi leírása a szerző összevetéséhez (`author-check.hu.md`) | Claude, Claude Opus 5.6 | `author-check.hu.md` |
| a specifikáció elvetett 3. változata (`history/`) | Gemini 3.1 Pro, Google Colabban, Lean-fordítóval | a szerző közlése |

**Független specifikáció.** A GPT-6 a cikk függelékeinek szövegéből, a tárhely ismerete nélkül Lean-specifikációt
írt a cikk kilenc állításáról (2., 9., 14., 19(a), 19(b), 21(a), 22(a), 22(b) tétel és 10. következmény), 16
Lean-állításban. Fordítója nem volt, ezért a Claude Code egy `open` sort és egy típusosztály-példányt adott hozzá;
egyetlen definíció és állítás sem változott. A `Bridge.lean` bizonyítja, hogy a specifikáció és a tárhely definíciói
egyenértékűek, a `Solution.lean` a tárhely tételeiből levezeti a 16 állítást, és a Lean Comparator a Lean kerneljével
és a `nanoda`-val is elfogadja az eredményt. Egy helyen a két modell eltér: a GHZ-eszköz a specifikációban csak a saját
korábbi kérdéseit látja, a tárhelyen az összes korábbi kérdést; a tárhely tétele az általánosabb
(`verification/differences.md`). A specifikáció egy korábbi változata azért bukott meg, mert üresek voltak a
definíciói, és ezt az ellenőrzés kiszűrte.

Ez azt tanúsítja, hogy a tárhely bizonyítja, amit a specifikáció mond. Azt nem tanúsítja, hogy a specifikáció ugyanazt
mondja, mint a cikk. A szerző 2026. december 30-án tételenként összevetette a cikket a specifikáció köznyelvi
leírásával, és mind a kilenc állítást egyezőnek ítélte (`verification/author-check.hu.md`). A Lean-kódot nem
ellenőrizte, és nem független értékelő.

**A második rész.** A többi számozott állításról szintén a GPT-6 írt fájlokat: 81 kért állítás, nyolc fájlban, majd későbbi
fájlok a hiányokhoz. A Claude Code technikai javításai után a nyolc fájl lefordul; a javításokat a `REPORT.md` soronként
felsorolja. Két javítás több volt jelölésnél, ezekre a szerző engedélyt adott: egy definíció válaszhalmaza általános lett, és a
3. tételről szóló rész kimaradt. A 81 állításból 73 bizonyítva van, és a Comparator elfogadja. Egy hamis volt, mert a 21(d)
tételt túl tágan olvasta; helyette három elfogadott állítás áll (`Challenge5a.lean`). A másik hét üres: olyan univerzális gépről
vagy felsorolásról szól, amilyen az ottani definícióval nem létezhet. Ennek a hétnek az új változata a `Challenge6.lean` és a
`Challenge6b.lean` fájlban van. Az állításaik igazak, és a definícióik másolatán bizonyítva is vannak (`Solution6.lean`,
`Solution6b.lean`), de a `Challenge6.lean` a beérkezett alakjában nem fordul le: egy definícióban öt kifejezés rosszul van sorokra
törve, és egy jelölés elavult. Amíg a fájl nincs kijavítva, a Comparator nem ellenőrizheti ezt a hét állítást, ezért nem számítanak
elfogadottnak. A 3. tételről, a 15. következményről, a 18(d) állítás Kleene O-ra vonatkozó részéről és a 22(d) tételről szólnak. A
`Challenge6b.lean` további három állítása, a 18(c)-ről és a 21(e)-ről, nem használja a hibás fájlt; ezeket a Comparator elfogadja
(`Challenge6a.lean`). A cikk 22 számozott állításából 18-at teljesen fednek elfogadott specifikált állítások, kettőt részben (19. és
22. tétel), kettőt egyáltalán nem (3. tétel, 15. következmény). A második részt a szerző nem vetette össze a cikkel. Részletek: `verification/differences.md`, 6. pont.

A többi átnézést és összevetést mind MI végezte. A bizonyításokat ember nem ellenőrizte. A
Lean-állítások és a cikk egyezését kilenc állításnál a szerző is összevetette, köznyelvi leírás alapján.

---

## 7. Fordítás és ellenőrzés

Követelmény: [elan](https://github.com/leanprover/elan). A `lean-toolchain` fájl a Lean
4.37.1-et, a `lakefile.toml` a Mathlib `v4.37.1`-et rögzíti.

```bash
git clone https://github.com/robertlakatos/describability.git
cd describability
lake exe cache get          # a Mathlib előfordított változata (forrásból fordítás helyett)
lake build                  # a projekt fordítása, a #print axioms kimenetekkel
./verification/verify.sh   # a teljes gépi ellenőrzés (7 lépés)
./verification/spec-check.sh   # csak a független specifikáció (a 7. lépés, kb. 5 perc)
```

Egy fájl önálló ellenőrzése: `lake env lean Describability/Hyp1.lean`.

## 8. Fájlszerkezet

```
describability/
├── Describability.lean          a gyökérmodul (minden fájlt importál)
├── Describability/
│   ├── Tarski.lean           szintaxis, igazság, H5, y* egyértelműsége (13. állítás magja)
│   ├── Cantor.lean           Cantor-tér, biztos igazolhatóság, 1(a), 2. és 9. tétel topológiai magja
│   ├── Thm2.lean             K; 1. tétel (a)(b), 2. tétel, 4(c) első állítása
│   ├── Lemma8.lean           8. lemma
│   ├── Thm9.lean             7. lemma, 9. tétel, 10. következmény
│   ├── Sanity.lean           nemürességi ellenőrzések
│   ├── Coin.lean             érmetörvények; 4(a), 5. tétel
│   ├── Chaitin.lean          Kolmogorov-bonyolultság (kódszám és bithossz); 3. tétel
│   ├── FiniteRes.lean        teljes variációs távolság, kiszámítható törvény; 6. tétel
│   ├── Thm4bc.lean           véletlent használó gép; 4(b), 4(c)
│   ├── Godel.lean            Gödel-számozás, primitív rekurzív szintaktikai műveletek
│   ├── Arith.lean            aritmetizálás (β-függvény); χ_TA nem kiszámítható
│   ├── Sigma1.lean           Δ₀-formulák, Σ₁-reprezentálhatóság
│   ├── Lemma11.lean          Π₁-felsorolás; 11. lemma; H1, H3 feltétel nélkül
│   ├── Prop12.lean           12. állítás, H1 és H3 (általános R-re)
│   ├── Prop12H2.lean         12. állítás, H2
│   ├── PA1.lean, PA2.lean, PA3.lean   Peano-aritmetika: helyettesítés, levezetés, helyesség, teljesség
│   ├── Prop12H4.lean         Rosser-mondat; 12. állítás, H4
│   ├── Prop13.lean           13. állítás, tanúsítási formátum, a 14. tétel aritmetikus f-re
│   ├── Hyp1.lean             Σ¹₁, Δ¹₁, hiperaritmetikus; 14(b)
│   ├── Thm14Converse.lean    14(a) és a jellemzés: hiperaritmetikus ⇔ eff. biztosan cáfolható formátum
│   ├── Interactive.lean      B.16–B.17.: interaktív bíró, emlékezet nélküli és emlékező válaszadó
│   ├── Oracle.lean           B.18.: orákulumos bíró; 2. és 9. tétel, {χ} x-re relatíve
│   ├── OracleThm14.lean      B.18.: 14. tétel x-re relatíve; Baire-tér
│   ├── Bell.lean             B.19.: Bell-típusú feltevések, CHSH, GHZ
│   ├── BellRandom.lean       B.19.: véletlen bemenetek
│   ├── RandomJudge.lean      B.21.: a véletlent használó bíró
│   ├── RandomInteractive.lean   B.21.: ugyanez alkalmazkodó kérdezéssel
│   ├── BellStat.lean         B.20.: statisztikai Bell-tanúsítás, pontos feltétel
│   ├── BellStatRandom.lean   B.20.: ugyanez véletlen bemenettel; a pontosság határa
│   ├── RelTools.lean        eszközök az orákulumra relatív kiszámíthatósághoz
│   ├── MachineSide.lean      B.22.: a K hipotézis: „a válaszadó gép”
│   ├── Gradual.lean          B.21.: fokozatos igazolás = 1 valószínűségű igazolás
│   ├── Lucas.lean            B.22.: {χ_TA} igen–nem válaszokkal
│   ├── HighOracle.lean       B.22.: mely orákulumok igazolják K-t határértékben: a magas fokúak
│   ├── OracleSupplement.lean   két orákulumos tétel Kleene O-ra és ℕ^ℕ-re kimondva
│   ├── PaperSupplement.lean   a cikk mondatainak saját tétel nélküli részei
│   ├── ChaitinOptimal.lean   3. tétel minden additívan optimális gépre
│   ├── GameDefs.lean, GameCore.lean   a játék véges magja: definíciók és tételek
│   ├── Hyp2.lean             univerzális Σ¹₁ halmaz, Kleene–Brouwer, W; 15. következmény (W)
│   ├── Hyp3.lean             Kleene O; 15. következmény (O); W, O Π¹₁-nehéz
│   ├── Pi11Complete.lean    W, O Π¹₁-beli, tehát Π¹₁-teljes
│   ├── Remarks.lean     a cikk számozatlan kijelentései
│   ├── Background.lean           az A.3., az A.5. és a B.13. pont háttérállításai (nyílt halmazok, fák, ℕ^ℕ)
│   ├── Undefinability.lean   Tarski definiálhatatlansági tétele
│   ├── FiniteAlphabet.lean       8. lemma és 9. tétel véges ábécére
│   ├── Enumerations.lean       11. lemma, 12. állítás H1–H3 tetszőleges Π₁-felsorolásra
│   ├── Reindexing.lean      H4, H5 és a H5-ből kapott formátumok a cikk σ-felsorolásos ábrázolásában
│   ├── NormalForm1.lean, NormalForm2.lean   Kleene normálforma-tétele (másodrendű aritmetika)
│   ├── Hyperarithmetic1–5.lean   hiperaritmetikus hierarchia, korlátossági tétel, Suslin–Kleene
│   └── PAEquiv1–5.lean         a PA-kalkulus egyenértékűsége a tankönyvi Hilbert-PA-val
├── verification/
│   ├── verify.sh          a teljes gépi ellenőrzés
│   ├── game-core.sh       a game/game-core.json összevetése a program kimenetével
│   ├── AxiomAudit.lean       axióma-audit minden deklarációra
│   ├── Names.lean            névlista a független kernel exportjához
│   ├── spec-check.sh      a független specifikáció ellenőrzése
│   ├── Challenge.lean, ambiguities.md   függetlenül írt specifikáció (szándékosan tartalmaz `sorry`-t)
│   ├── blind-spec-input.md   a szöveg, amelyből a specifikáció készült
│   ├── Challenge2.lean, 2b, 2c, 3, 3b, 4, 4b, 4c, ambiguities2.md, blind-spec-input-2.md
│   │                         a specifikáció második része
│   ├── Challenge5a.lean, Challenge6a.lean   hat későbbi állítás, szó szerint kiemelve le nem forduló fájlokból
│   ├── Challenge6.lean, Challenge6b.lean    a hiányzó állítások legújabb változata; a `Challenge6.lean` nem fordul le, ezért egyiket sem fordítjuk
│   ├── Bridge6*.lean, Solution6.lean, Solution6b.lean, NonVacuity6*.lean, negative6*/   az állításaik bizonyítása a definíciók másolatán
│   ├── extract-check.py      szó szerint egyeznek-e a kiemelt és a másolt szövegek a beérkezett fájlokkal
│   ├── fordito-uzenetek.md, -2, -3, -4, -5   a fordító üzenetei a második rész változatairól és a későbbi fájlokról
│   ├── blind-spec-feedback-2.md   az első visszajelzés a specifikáció írójának, a cikk pontosított mondataival
│   ├── blind-spec-feedback-3b.md  visszajelzés a `Challenge2.lean`-ről, még egy pontosított mondattal
│   ├── blind-spec-feedback-4.md   a későbbi fájlok előtti visszajelzés, hat szövegrész végleges alakjával
│   ├── Refuted2.lean, Refuted3.lean, Empty4c.lean   a második rész hamis és üres állításai; a bizonyítások
│   ├── Bridge2*.lean, Bridge3*.lean, Bridge4*.lean, PrivateNames.lean   hidak a második rész definícióihoz
│   ├── SolutionX.lean, comparatorX.json, NonVacuityX.lean, SpecLintX.lean, negativeX/   ugyanaz a `ChallengeX.lean`-hez (X = 2, 2b, 2c, 3, 3b, 4, 4b, 5a, 6a), mint lent az első részhez
│   ├── PaperA8.lean          a cikk A.8. pontjának definíciói és a tárhelyéi egyenértékűek
│   ├── PaperB.lean           a 21. és a 22. tétel azon mondatai, amelyek a könyvtárban csak részben vagy sehogy sincsenek meg
│   ├── Bridge.lean           a specifikáció és a tárhely definíciói egyenértékűek
│   ├── Solution.lean, comparator.json   a specifikált állítások bizonyítva; a Comparator beállításai
│   ├── NonVacuity.lean, HypothesesSatisfiable.lean   példák: egy fogalom sem üres, a feltételek nem ellentmondásosak
│   ├── SpecLintCore.lean, SpecLint.lean, lint-control.lean   automatikus ürességvizsgálat, kontrollfájllal
│   ├── negative/, NegativeLemmas.lean   25 szándékosan elrontott változat, mindegyik cáfolva
│   ├── differences.md        a specifikáció, a tárhely és a cikk összevetése
│   ├── author-check.hu.md    a szerző összevetése a cikk és a specifikáció között
│   ├── review.json           minden specifikált állítás a definícióival és visszafordítással (angolul)
│   └── history/              kivezetett fájlok: a specifikáció 3. változata, a `Challenge5.lean`, egy hamis állítás; már nem ellenőrizzük
├── .github/workflows/        CI: fordítás és teljes gépi ellenőrzés minden pushnál
├── game/game-core.json     a játék véges adatai, a `lake exe gamecore` kimenete
├── GameCoreMain.lean         a kiíró program
├── assets/                   a játék borítóképei a két README-hez
├── CITATION.cff              hogyan kell hivatkozni a cikkre
├── LICENSE                   Apache License 2.0
├── lakefile.toml
└── lean-toolchain
```

## Hogyan hivatkozz rá?

Lakatos, R. (2026). *Shadows and Objects: Observational Limits on Producibility by Turing Machines* (1.0. változat). Preprint, Zenodo. https://doi.org/10.5281/zenodo.25763883

A rekordban a cikk magyarul és angolul, a LaTeX-forrás és a közreműködést rögzítő közös munkanapló található. A preprintet szakmai bírálók még nem értékelték.

## Licenc

Copyright 2026 Lakatos Róbert. A kód licence Apache 2.0 ([`LICENSE`](LICENSE)); a cikkből átvett szöveg (`verification/blind-spec-input.md`, `verification/blind-spec-input-2.md`, `verification/blind-spec-feedback-2.md`, `verification/author-check.hu.md` és az idézett mondatok) licence [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

## Hivatkozások

- Kelly, K. T., Schulte, O. (1995). The computable testability of theories making uncomputable
  predictions. *Erkenntnis* 43, 29–66. DOI: 10.1007/BF01131839.
- Kihara, T., Marcone, A., Pauly, A. (2020). Searching for an analogue of ATR₀ in the Weihrauch
  lattice. *Journal of Symbolic Logic* 85, 1006–1043.
- Monin, B., Patey, L. (2019). Π⁰₁-encodability and omniscient reductions. *Notre Dame Journal of
  Formal Logic* 60(1), 1–12.
- Cenzer, D. (1999). Π⁰₁ classes in computability theory. In: Griffor (szerk.), *Handbook of
  Computability Theory*, North-Holland, 37–85.
- Hinman, P. G. (1978). *Recursion-Theoretic Hierarchies*. Perspectives in Mathematical Logic.
  Springer.
- Kreisel, G. (1959). Analysis of the Cantor–Bendixson theorem by means of the analytic
  hierarchy. *Bulletin de l'Académie Polonaise des Sciences, Série des sciences mathématiques,
  astronomiques et physiques* 7, 621–626.
- Angluin, D. (1988). Queries and concept learning. *Machine Learning* 2(4), 319–342.
- Bendersky, A., de la Torre, G., Senno, G., Figueira, S., Acín, A. (2016). Algorithmic
  pseudorandomness in quantum setups. *Physical Review Letters* 116, 230402.
- Bendersky, A., Senno, G., de la Torre, G., Figueira, S., Acín, A. (2017). Nonsignaling
  deterministic models for nonlocal correlations have to be uncomputable. *Physical Review
  Letters* 118, 130401.
- Block, N. (1981). Psychologism and behaviorism. *Philosophical Review* 90, 5–43.
- Brassard, G., Broadbent, A., Tapp, A. (2005). Quantum pseudo-telepathy. *Foundations of Physics*
  35, 1877–1907.
- Kelly, K. T. (1996). *The Logic of Reliable Inquiry*. Oxford University Press. DOI:
  10.1093/oso/9780195091953.001.0001.
- Mermin, N. D. (1990). Quantum mysteries revisited. *American Journal of Physics* 58, 731–734.
- Moschovakis, Y. N. (2009). *Descriptive Set Theory*, 2nd ed. American Mathematical Society.
- Brendle, J., Brooke-Taylor, A., Ng, K. M., Nies, A. (2014). An analogy between cardinal
  characteristics and highness properties of oracles. arXiv:1404.2839.
- Jockusch, C. G. (1972). Degrees in which the recursive sets are uniformly recursive. *Canadian
  Journal of Mathematics* 24(6), 1092–1099. DOI: 10.4153/CJM-1972-113-9. (A következő
  tétel idézi, onnan vettük.)
- Kjos-Hanssen, B., Stephan, F., Terwijn, S. A. (2017). Covering the recursive sets.
  arXiv:1712.05875.
- Bierhorst, P. (2014). A rigorous analysis of the Clauser–Horne–Shimony–Holt inequality experiment
  when trials need not be independent. *Foundations of Physics* 44, 736–761.
- Chadha, R., Sistla, A. P., Viswanathan, M. (2011). Power of randomization in automata on infinite
  strings. *Logical Methods in Computer Science* 7(3:22).
- Church, A. (1940). On the concept of a random sequence. *Bulletin of the American Mathematical
  Society* 46, 130–135.
- Cirel'son (Tsirelson), B. S. (1980). Quantum generalizations of Bell's inequality. *Letters in
  Mathematical Physics* 4, 93–100.
- Cleve, R., Høyer, P., Toner, B., Watrous, J. (2004). Consequences and limits of nonlocal
  strategies. *Proceedings of the 19th IEEE Conference on Computational Complexity*, 236–249.
- Gill, R. D. (2003). Time, finite statistics, and Bell's fifth position. In: *Foundations of
  Probability and Physics – 2*, Växjö University Press, 179–206.
- Ki, H., Linton, T. (1994). Normal numbers and subsets of ℕ with given densities. *Fundamenta
  Mathematicae* 144, 163–179.
- Pitt, L. (1989). Probabilistic inductive inference. *Journal of the ACM* 36(2), 383–433.
  DOI: 10.1145/62044.62053.
- Turing, A. M. (1950). Computing machinery and intelligence. *Mind* 59, 433–460.
