# Jelentés: az „Árnyékok és tárgyak” cikk állításainak gépi ellenőrzése Lean 4-ben

Dátum: 2026-12-30

## Összefoglaló

Mindkét cél teljesült. A feladaton túl formalizálva van a 8. lemma, a 9. tétel, valamint az 1. és a 2. tétel kiszámíthatósági része. A második körben („könnyű és közepes csomag”) elkészült a 3., az 5. és a 6. tétel, a 4. tétel (a) része, valamint a 12. állítás H1 és H3 sora. A harmadik körben elkészült a nyelv Gödel-számozása, és erre építve a 13. állítás teljes egészében, valamint a 14. tétel (a) része. A negyedik körben elkészült az aritmetizálás: a primitív rekurzív függvények reprezentálhatósága az aritmetika nyelvén. Ebből bizonyítva van, hogy χ_TA nem kiszámítható (a cikkben Tarski tételére hivatkozó lépés), valamint a 11. lemma egy konkrét Π₁-felsorolásra. Így a korábbi két átvett feltétel megszűnt: a 13. állítás „H5 minden gépet kizár” része és a 12. állítás H3 sora is feltétel nélkül bizonyított. Az ötödik körben elkészült a 12. állítás H2 és H4 sora. A H4 sorhoz meg kellett építeni a Peano-aritmetika levezetési rendszerét (primitív rekurzív bizonyításellenőrzéssel), bizonyítani a helyességét és Σ₁-teljességét, és erre építve a Rosser-érvet. Ezzel a 12. állítás táblázatának mind a négy sora formalizálva van. A hatodik körben elkészült a 4. tétel (b) része (de Leeuw–Moore–Shannon–Shapiro, Sacks: amit véletlent használó gép pozitív valószínűséggel előállít, az kiszámítható) és a (c) rész második fele, így a 4. tétel teljes. A hetedik körben elkészült a 14. tétel (b) része és a 15. következmény, W-re és Kleene O-ra is. Ezzel a cikk mindegyik számozott tétele, lemmája, állítása és következménye szerepel a formalizálásban, átvett feltétel nélkül. A nyolcadik körben a projekt új nevet kapott (`Describability`), független validáláson ment át (két külső kernel-ellenőrző és három független tartalmi átnézés, lásd „Validálás”), és a cikk öt számozatlan, de bizonyítással ellátott kijelentése is formalizálva lett; az ehhez használt definíciós választásokat (Σ¹₁ normálalakban, hiperaritmetikus := Δ¹₁) lásd az eltéréseknél. A kilencedik körben minden olyan állítás gépi bizonyítást kapott, amelyet korábban csak szövegesen indokoltunk: Tarski definiálhatatlansági tétele, a 2.4–2.5. és a 4.4. pont háttérállításai, a 8. lemma és a 9. tétel tetszőleges véges ábécére, a 3. tétel bithosszal mért bonyolultsággal, a 11. lemma és a 12. állítás H1–H3 sora *tetszőleges* kiszámítható Π₁-felsorolásra, a kvantorblokkok összevonása, valamint a 12. állítás H4 sora, a 13. állítás és a 14(a) tétel a cikk saját ábrázolásában (mondat-felsorolás, egy számba kódolt válaszpár). W-ről és O-ról a Π¹₁-nehézség is bizonyítva van; a tizenegyedik körben a Π¹₁-beliség is, így mindkettő Π¹₁-teljes. Ami ezután sem formalizált, azt az „Ami nincs formalizálva” rész sorolja fel, indoklással; a dokumentációból eltávolítottunk minden olyan matematikai állítást, amelyhez nincs gépi bizonyítás és nem kifejezetten irodalmi hivatkozásként szerepel. A tizedik körben a két, addig csak irodalmi hivatkozással alátámasztott definíciós választás is bizonyítást kapott: Kleene normálforma-tétele (a normálalakos Σ¹₁ = a másodrendű aritmetika Σ¹₁-formuláival definiálható), a Suslin–Kleene-tétel (a hiperaritmetikus hierarchiát felépítve: gráfja Δ¹₁ ⇔ f ≤_T H(a) valamely a ∈ O-ra), valamint a projekt PA-kalkulusának egyenértékűsége a tankönyvi, Hilbert-stílusú PA-val. A tizenegyedik körben bizonyítást kapott, hogy W és Kleene O Π¹₁-beli, így (a korábbi Π¹₁-nehézséggel együtt) Π¹₁-teljes. A tizenkettedik körben bizonyítást kapott a 14(b) tétel megfordítása: minden hiperaritmetikus függvénynek van effektíven biztosan cáfolható tanúsítási formátuma, így a 14. tétel teljes jellemzése (`thm14_iff`) is formalizálva van. Ez ismert eredmény (Monin & Patey 2019; Kihara, Marcone & Pauly 2020, Corollary 3.3); az eredményeink eredetét az „Észrevételek” 17. pontja sorolja fel. A tizenharmadik körben elkészült az 5.3. szakasz három iránya: a negatív eredmények interaktív bíróra is érvényesek; az orákulumos bíróra vonatkozó (ismert) relativizált alakok; valamint az, hogy milyen Bell-típusú feltevések mellett tanúsítható a nem-gépiség. A tizennegyedik kör a véletlent használó bírót és a zajtűrő Bell-tanúsítást tárgyalja, a tizenötödik a „válaszadó gép” hipotézist és a kapcsolatot Kelly (1996) eredményeivel. A tizenhetedik körben a cikkhez tartozó játék véges számításai Lean-definíciókat és tételeket kaptak.

- A projekt hiba nélkül lefordul (`lake build`), tiszta újrafordítással is.
- 1508 tétel van benne, és mindegyik után áll egy `#print axioms`.
- Mind az 1508 csak a `propext`, `Classical.choice` és `Quot.sound` axiómák valamely részhalmazát használja; 58 tétel egyiket sem.
- Nincs `sorry`, `admit`, saját `axiom`, `native_decide` vagy `implemented_by`.
- A build-figyelmeztetések mind a Mathlib stílus-linterétől jönnek: „module system” megjegyzés (fájlonként ismétlődve), Mathlib copyright-fejléc, `.1`/`.2` projekciók, 100 karakternél hosszabb sorok, „flexible” `simp`, `show` használata, 200 sornál hosszabb parancs, nem használt `Decidable` példány-feltétel. Néhány régebbi fájlban (`NormalForm1–2`, `Hyperarithmetic1–3`) elavult (deprecated) név, nem használt `simp`-argumentum vagy változó is előfordul; a korábbi változat tévesen írta, hogy ilyen nincs. Egyik sem érinti a helyességet.

Környezet: Lean 4.37.1, Mathlib `v4.37.1` (a gyorsítótárból töltve, forrásból fordítás nem kellett).

Újrafordítás:

```
lake exe cache get          # a Mathlib előfordított változata
lake build
./verification/verify.sh   # a teljes gépi ellenőrzés, lásd lent
```

Minden Lean-tétel fölött komment áll. A cikk állításainak megfelelő tételeknél ez docstring: megmondja, a cikk melyik állításának felel meg, és miben tér el tőle a formalizálás. A segédlemmák fölött egysoros komment áll („Segédlemma a(z) … állításhoz; a cikkben nincs önálló megfelelője”).

*Javítás:* a korábbi jelentések azt írták, hogy minden tétel fölött docstring áll. Ez a segédlemmák nagy részére (kb. 360 tételre, főleg a korábbi körök fájljaiban) nem volt igaz. Az ötödik körben mindegyik megkapta a fenti egysoros kommentet; a tételek tartalma nem változott.

## Fájlok

| Fájl | Tartalom |
| --- | --- |
| `Describability/Tarski.lean` | 1. cél: szintaxis, igazság, helyettesítés, H5, y*, egyértelműség (13. állítás magja) |
| `Describability/Cantor.lean` | 2. cél, topológiai rész: 1(a), 8. lemma magja, 9. tétel magja, 2. tétel absztrakt alakja |
| `Describability/Thm2.lean` | K (kiszámítható sorozatok); 1(a) és 1(b) teljes alakja, 2. tétel ¬K-ra, 4(c) első állítása |
| `Describability/Lemma8.lean` | 8. lemma teljes alakja: kiszámítható Π⁰₁-osztály izolált pontja kiszámítható |
| `Describability/Thm9.lean` | 7(a), 7(b) lemma; 9. tétel mindkét állítása; 10. következmény |
| `Describability/Sanity.lean` | Ellenőrző példák arra, hogy a definíciók nem üresek vagy triviálisak |
| `Describability/Coin.lean` | Érmetörvények a Cantor-téren; 4. tétel (a); 5. tétel |
| `Describability/Chaitin.lean` | Kolmogorov-bonyolultság (programkód-szám és bithossz); 3. tétel mindkét mértékkel |
| `Describability/FiniteRes.lean` | Cilinderek, teljes variációs távolság, kiszámítható törvény; 6. tétel |
| `Describability/Prop12.lean` | 12. állítás, H1 és H3 sor |
| `Describability/Godel.lean` | Gödel-számozás: `Term ≃ ℕ`, `Formula ≃ ℕ`, a szintaktikai műveletek primitív rekurzivitása |
| `Describability/Prop13.lean` | 13. állítás indexelt alakban (cáfolhatóság, gépek kizárása, formátum); tanúsítási formátum; 14. tétel (a) |
| `Describability/Arith.lean` | Aritmetizálás: primitív rekurzív függvények reprezentálhatósága (β-függvény); a megállás formulája; χ_TA nem kiszámítható; „H5 minden gépet kizár” |
| `Describability/Sigma1.lean` | Korlátos (Δ₀) formulák; Σ₁-reprezentálhatóság: minden primitív rekurzív F-re z = F(x⃗) ⇔ ∃w δ(w, z, x⃗), δ Δ₀ |
| `Describability/Lemma11.lean` | A megállás Σ₁-alakban; primitív rekurzív Δ₀-felismerő és -kiértékelő; a Π₁-mondatok felsorolása; 11. lemma; 12. állítás H1, H3 feltétel nélkül |
| `Describability/Prop12H2.lean` | 12. állítás, H2 sor (általános R-re és a konkrét Π₁-felsorolásra) |
| `Describability/PA1.lean` | Általános helyettesítés (term a k-adik változó helyére, eltolással); szemantikája; primitív rekurzív |
| `Describability/PA2.lean` | A PA levezetési rendszere: axiómák, 12 szabály, primitív rekurzív bizonyításellenőrzés, helyesség |
| `Describability/PA3.lean` | Levezetett szabályok (ítéletlogika, egyenlőség, számjegy-aritmetika, korlátos kvantor); Δ₀- és Σ₁-teljesség |
| `Describability/Prop12H4.lean` | 12. állítás, H4 sor: Rosser-mondat, H4 definíciója, nem üres, Π⁰₁, minden gépet kizár |
| `Describability/Thm4bc.lean` | Véletlent használó gép; sűrűségi lemma a Cantor-téren; 4. tétel (b) és (c) második fele |
| `Describability/Hyp1.lean` | Σ¹₁ halmazok és hipotézisek, Δ¹₁, hiperaritmetikus függvény; 14. tétel (b) |
| `Describability/Hyp2.lean` | Univerzális Σ¹₁ halmaz, átlós érv; Kleene–Brouwer-rendezés; W; 15. következmény W-re; U-ról W-re vivő visszavezetés |
| `Describability/Hyp3.lean` | Kleene O; visszavezetés a rekurziótétellel; 15. következmény O-ra; Π¹₁; W és O Π¹₁-nehéz |
| `Describability/Remarks.lean` | A cikk számozatlan kijelentései: H4 kontinuum számossága; H3 = H1 ∩ H2; H2, H3 topologikus cáfolhatósága; nem kiszámítható f formátuma kizárja a gépeket; a megállási idős ellenpélda; W ≠ ∅, 2 ∈ O |
| `Describability/Background.lean` | 2.4–2.5. és 4.4. pont: biztosan igazolható = nyílt (mindkét irány), Π⁰₁ = kiszámítható fák ágai, nem üres Π⁰₁-osztály kiszámítható elem nélkül, 7. lemma és Π⁰₁ ⇔ eff. biztosan cáfolható ℕ^ℕ-ben |
| `Describability/Undefinability.lean` | Tarski definiálhatatlansági tétele (diagonális lemmával) |
| `Describability/FiniteAlphabet.lean` | A 8. lemma és a 9. tétel tetszőleges véges {0, …, k−1} ábécére (blokk-kódolással a Cantor-térre) |
| `Describability/Enumerations.lean` | A 11. lemma és a 12. állítás H1–H3 sora tetszőleges kiszámítható Π₁-felsorolásra; kvantorblokk összevonása |
| `Describability/Reindexing.lean` | A 12. állítás H4 sora, a 13. állítás és a 14(a) tétel a cikk ábrázolásában (σ-felsorolás, számba kódolt pár); ilyen felsorolás létezése |
| `Describability/NormalForm1.lean` | Kleene normálforma, 1. rész: zártsági kalkulus (`Op`, `S11`) a ∃z∀k-alakú Σ¹₁ relációkra (∧, ∨, ∃x, ∀x, ∃f), normálalakra hozás |
| `Describability/NormalForm2.lean` | Kleene normálforma, 2. rész: másodrendű aritmetika nyelve és szemantikája, Σ¹₁-formulák; `kleene_normal_form`, `kleene_normal_form_cl`, `hyperarithmetic_iff_formula` |
| `Describability/Hyperarithmetic1.lean` | Hiperaritmetikus hierarchia: <_O és jólfundáltsága, relativizált ugrás, Turing-visszavezetés, H(a) halmazok, `HYP` |
| `Describability/Hyperarithmetic2.lean` | Δ-zártsági kalkulus; H(a) gráfja Δ¹₁; Suslin–Kleene, HYP ⇒ Δ¹₁ |
| `Describability/Hyperarithmetic3.lean` | Fák rangja (`Acc.rank`), rangösszevetés, beágyazások; Σ¹₁-korlátossági tétel |
| `Describability/Hyperarithmetic4.lean` | O-jelölések a kiszámítható fa csúcsaihoz (rekurziótétellel), H-szeletek |
| `Describability/Hyperarithmetic5.lean` | Effektív transzfinit rekurzió; Suslin–Kleene, Δ¹₁ ⇒ HYP; `suslin_kleene` |
| `Describability/PAEquiv1.lean` … `PAEquiv5.lean` | Tankönyvi Hilbert-PA (`HProv`) és a projekt szekventkalkulusa (`Prov`) egyenértékűsége; `pa_equivalence` |
| `Describability/Pi11Complete.lean` | W ∈ Π¹₁, O ∈ Π¹₁ (O mint legkisebb aritmetikusan zárt halmaz); W és O Π¹₁-teljes |
| `Describability/Thm14Converse.lean` | A 14(b) tétel megfordítása: minden hiperaritmetikus f-nek van eff. biztosan cáfolható formátuma; `thm14_iff` |
| `Describability/Interactive.lean` | 5.3. A irány: interaktív bíró; emlékezet nélküli és emlékező válaszadó; az 1., 2., 9., 14. tétel és a 10. következmény interaktív alakja |
| `Describability/Oracle.lean` | 5.3. B irány: orákulumos bíró; topologikus = valamely orákulumra effektív; 2. és 9. tétel relativizálva; {χ} orákulumigénye |
| `Describability/OracleThm14.lean` | 5.3. B irány: a 14. tétel relativizálva; a Baire-tér esete |
| `Describability/Bell.lean` | 5.3. C irány: elkülönített eszközök, kitalálhatatlan bemenet; CHSH és GHZ |
| `Describability/BellRandom.lean` | 5.3. C irány: véletlen bemenetek; a bemeneti feltevés nem tesztelhető |
| `Describability/RandomJudge.lean` | 4.5., 5.8.: a véletlent használó bíró; küszöbtétel, ¬K, 1 valószínűségű igazolás, 9. és 14. tétel |
| `Describability/RandomInteractive.lean` | 4.5., 5.8.: véletlent használó, alkalmazkodva kérdező bíró |
| `Describability/BellStat.lean` | 4.7., 5.8.: statisztikai Bell-tanúsítás, pontos feltétel, megfigyelhetőség |
| `Describability/BellStatRandom.lean` | 4.7., 5.8.: véletlen bemenet; a pontosság csak egyenletes eloszlásra áll; a feltevés nem igazolható |
| `Describability/RelTools.lean` | Eszközök az orákulumra relatív kiszámíthatósághoz |
| `Describability/MachineSide.lean` | A K hipotézis („a válaszadó gép”): igazolható, de nem géppel; véletlent használó bíró |
| `Describability/Gradual.lean` | Fokozatos igazolás = 1 valószínűségű igazolás |
| `Describability/Lucas.lean` | {χ_TA} igen–nem válaszokkal |
| `Describability/HighOracle.lean` | K pontosan a magas fokú orákulumokkal igazolható határértékben |
| `Describability/OracleSupplement.lean` | Két orákulumos tétel Kleene O-ra és ℕ^ℕ-re kimondva |
| `Describability/PaperSupplement.lean` | A cikk mondatainak saját tétel nélküli részei; a 19(c) pontos alakja |
| `Describability/ChaitinOptimal.lean` | 3. tétel minden additívan optimális gépre (a szokásos KC) |
| `Describability/GameDefs.lean`, `GameCore.lean` | A játék véges magja: definíciók (Mathlib nélkül) és tételek |
| `GameCoreMain.lean`, `game/game-core.json` | A definíciókat kiíró program és a kiírt adatok |
| `verification/` | A gépi ellenőrzés szkriptje (`verify.sh`), a játékadatok összevetése (`game-core.sh`), axióma-audit, névlista a független kernelhez |

## Mi fordult le

Minden alább felsorolt tétel lefordul, és csak a megengedett axiómákat használja.

### 1. cél: Tarski-tanúsítvány (13. állítás)

| A cikkben | Lean-név | Megjegyzés |
| --- | --- | --- |
| a helyettesítés nem növeli a logikai jelek számát | `Formula.size_inst` | a feladatban kért külön lemma |
| helyettesítési lemma | `Formula.sat_inst`, `Sentence.isTrue_ex` | `∃x τ(x)` igaz ⇔ valamely `τ(m)` igaz |
| 13., „y* teljesíti a feltételeket” (1a) | `yStar_H5` | t = igazságérték, w = `Nat.find` |
| 13., t(σ) = true ⇔ σ igaz (1c) | `H5.t_iff_isTrue`, `H5_t_iff_isTrue` | indukció a logikai jelek számán |
| 13., egyértelműség (1b) | `H5.eq_yStar` | H5(y) ⇒ y = y* |
| 13., „H5 egyetlen elemből áll” | `H5_eq_singleton` | `{y \| H5 y} = {y*}` |

### 2. cél: topológiai tételek a Cantor-téren

| A cikkben | Lean-név | Megjegyzés |
| --- | --- | --- |
| 1. tétel (a), nyílt halmazokra | `thm1a_open` | nem üres nyílt U-nak van végül csupa false eleme |
| 2.4., biztosan igazolható ⇒ nyílt | `isOpen_of_surelyVerifiable` | |
| 1. tétel (a), módszeres alak | `thm1a` | |
| 8. lemma, topológiai mag | `lemma8_core` | ekvivalencia; C zártsága nem kell |
| 9. tétel, topológiai mag | `thm9_core`, `thm9_core'` | Mathlib: `Perfect.exists_nat_bool_injection` |
| 2. tétel, absztrakt alak | `thm2_abstract` | a `thm2_general` speciális esete |

### A feladaton túl: a kiszámíthatósági részek

| A cikkben | Lean-név | Megjegyzés |
| --- | --- | --- |
| K megszámlálható, D ⊆ K | `countable_K`, `D_subset_K` | |
| 1. tétel (a), teljes alak | `thm1a_computable` | van kiszámítható eleme |
| 1. tétel (b) | `thm1b` | K sem nem igazolható, sem nem cáfolható biztosan |
| 2. tétel (¬K határértékben sem igazolható) | `thm2` | tetszőleges M módszerre |
| 4. tétel (c), első állítás | `thm4c_not_surelyVerifiable` | |
| 8. lemma (x kiszámítható) | `lemma8` | a cikk algoritmusa, `Nat.rfindOpt`-tal |
| 7. lemma (a), (b) | `lemma7a`, `lemma7b` | |
| 9. tétel, Π⁰₁-osztályokra | `thm9_pi01` | |
| 9. tétel, első állítás | `thm9_limit` | határértékben igazolható ⇒ kontinuum |
| 9. tétel, második állítás | `thm9_refutable` | biztosan cáfolható ⇒ kontinuum |
| 10. következmény | `cor10`, `cor10_singleton` | a KK_f eset is |

### Második kör: a könnyű és a közepes csomag

| A cikkben | Lean-név | Megjegyzés |
| --- | --- | --- |
| 3. tétel (Chaitin) | `thm3` | erősebb alak: minden m ≥ c_F-re; rekurziótétellel (`Code.fixed_point₂`) |
| 4. tétel (a) | `thm4a`, `thm4a_ae` | szabályos érme: μ(K) = 0, azaz m.m. ω nem kiszámítható |
| 5. tétel | `thm5` | a leírható p-k halmaza megszámlálható, a nem leírhatóké nem |
| 6. tétel | `thm6` | van kiszámítható μ′, amelyre d_TV(μ↾n, μ′↾n) ≤ ε |
| 6. tétel, eseményekre | `thm6_event` | \|μ(A) − μ′(A)\| ≤ d_TV minden n-megfigyeléses A-ra |
| szabályos érme kiszámítható | `coin_half_computableLaw` | ellenőrzés, hogy a fogalom nem üres |
| 12. állítás, H1 sor | `prop12_H1` | nem zár ki minden gépet; eff. biztosan cáfolható; határértékben cáfolható és igazolható |
| 12. állítás, H3 sor | `prop12_H3` | minden gépet kizár; nem eff. biztosan cáfolható; határértékben cáfolható, de nem igazolható |

### Harmadik kör: Gödel-számozás, 13. állítás, 14. tétel (a)

| A cikkben | Lean-név | Megjegyzés |
| --- | --- | --- |
| mondatok kiszámítható felsorolása | `Term.equiv`, `Formula.equiv` | kölcsönösen egyértelmű, primitív rekurzív kódolás; `Primcodable` példány |
| strukturális rekurzió primitív rekurzív | `Term.primrec_rec`, `Formula.primrec_recK` | a ∃ alatt változó `k` paraméterrel is (Mathlib `Primrec.nat_omega_rec`) |
| helyettesítés, zártság, atomi igazság | `Formula.primrec_inst`, `Formula.primrec_cb`, `Formula.primrec_truthA` | primitív rekurzívak |
| 13., „H5 egyetlen elemből áll” (indexelt) | `prop13_singleton` | `H5N = {y*}` |
| 13., „H5 effektíven biztosan cáfolható” | `prop13_refutable` | a bizonyításban leírt módszer (`checkH5`), primitív rekurzív |
| 13., „H5 minden gépet kizár” | `prop13_excludes_iff` | pontosan akkor, ha χ_TA nem kiszámítható |
| 13., χ_TA-nak van eff. biztosan cáfolható formátuma | `prop13_format` | Φ a tₙ koordinátákat olvassa ki |
| Φ^y egyértékű | `Outputs.unique` | a Turing-funkcionál definíciójának ellenőrzése |
| 14. tétel (a) | `thm14a` | H = H5, Φ^y(n) = a legkisebb m, amelyre φ(n̄, m̄) válasza 1 |
| ellenőrző példák | `arithmeticFn_id`, `thm14a_id`, `const_not_mem_H5N` | a fogalmak nem üresek, H5 valóban megszorít |

### Negyedik kör: aritmetizálás, Tarski, 11. lemma

| A cikkben | Lean-név | Megjegyzés |
| --- | --- | --- |
| kiszámítható függvények reprezentálhatósága | `repr_of_primrec'` | minden `Nat.Primrec'` függvény gráfja definiálható; a rekurziós lépés a Mathlib `Nat.beta` β-függvényével |
| a β-függvény formulája | `sat_betaF`, `sat_betaD` | az utóbbi korlátos (Δ₀) formula |
| „a program megáll” mint mondat | `exists_haltF` | H(e) igaz ⇔ az e kódú program a 0 bemeneten megáll |
| 13., „Tarski tétele szerint χ_TA nem kiszámítható” | `chiTA_not_computable` | visszavezetés a megállási problémára (`ComputablePred.halting_problem`) |
| 13., „H5 minden gépet kizár” | `prop13_excludes` | **feltétel nélkül** |
| Σ₁-reprezentálhatóság | `reprS_of_primrec'` | z = F(x⃗) ⇔ ∃w δ, δ Δ₀ és w-ben monoton |
| a megállás Σ₁-alakban | `exists_haltD` | megáll ⇔ ∃W D(W, e), D Δ₀ |
| Δ₀-formulák felismerése és kiértékelése | `d0b_iff`, `primrec_d0b`, `ev_iff`, `primrec_ev` | primitív rekurzív, `Primrec.nat_omega_rec` saját gyerek-listával |
| Π₁-mondatok kiszámítható felsorolása | `psi`, `psi_enc`, `psi_closed` | ψₙ = ∀x δₙ(x); minden ∀x δ alakú Π₁-mondat szerepel benne |
| T = az igaz ψₙ indexei | `mem_Tset_iff`, `primrec_Rpi` | „x ellenpélda ψₙ-re” primitív rekurzív reláció |
| 11. lemma, első állítás | `lemma11a` | T nem eldönthető |
| 11. lemma, második állítás | `lemma11b` | ψₙ hamis ⇔ van primitív rekurzívan ellenőrizhető ellenpélda |
| 12. állítás, H1 sor (konkrét felsorolással) | `prop12_H1_arith` | |
| 12. állítás, H3 sor | `prop12_H3_arith` | **feltétel nélkül** |

### Ötödik kör: a 12. állítás H2 és H4 sora

| A cikkben | Lean-név | Megjegyzés |
| --- | --- | --- |
| H2 = {ω \| ψₙ igaz ⇒ ω(n) = 1} | `H2` | |
| H2, „nem zár ki minden gépet” | `H2_not_excludes` | a csupa 1 sorozat |
| H2, „effektíven nem cáfolható biztosan” | `H2_not_effSurelyRefutable` | a 11. lemmából (T nem eldönthető) |
| H2, „határértékben cáfolható” | `H2_effLimitRefutable` | a H3-nál leírt nₛ-módszer általánosítása (`refG`) |
| H2, „határértékben nem igazolható” | `H2_not_effLimitVerifiable` | közvetlen diagonalizáció a rekurziótétellel (lásd az eltéréseknél) |
| 12. állítás, H2 sor | `prop12_H2_arith` | a konkrét Π₁-felsorolással, **feltétel nélkül** |
| PA levezetési rendszere | `Prov`, `valid`, `primrec_provB` | a bizonyítás-ellenőrzés primitív rekurzív |
| PA helyessége | `prov_sound` | ami levezethető, az igaz (minden kiértékelésben) |
| Δ₀- és Σ₁-teljesség | `delta0_complete`, `sigma1_complete` | igaz Δ₀-mondat vagy tagadása, ill. igaz Σ₁-mondat levezethető |
| „a program 0-t / 1-et ad” Σ₁-alakban | `exists_sigma1D`, `outputs_iff'` | primitív rekurzív keresés Σ₁-formulája |
| Rosser-mondat | `rosser`, `rosser_prov`, `rosser_refut` | ha c 0-t ad: PA ⊢ ρ_c; ha 1-et: PA ⊢ ¬ρ_c |
| H4 = a PA teljes, ellentmondásmentes bővítései | `H4`, `H4_mem_of_prov`, `H4_closed`, `H4_exactly_one` | Th(ω) tartalmazza PA tételeit, deduktívan zárt |
| H4 nem üres (igaz aritmetika) | `trueArith_mem_H4`, `H4_nonempty` | PA helyességéből |
| H4, „minden gépet kizár” (Gödel–Rosser) | `H4_excludes` | |
| H4, „effektíven biztosan cáfolható” (Π⁰₁) | `H4_effSurelyRefutable` | a sértéseket kereső primitív rekurzív módszer (`checkH4`) |
| biztosan cáfolható ⇒ határértékben cáfolható és igazolható | `limit_of_surelyRefutable` | |
| 12. állítás, H4 sor | `prop12_H4` | mind a négy oszlop, **feltétel nélkül** |

### Hatodik kör: a 4. tétel (b) része és a (c) rész második fele

| A cikkben | Lean-név | Megjegyzés |
| --- | --- | --- |
| véletlent használó gép, „x-et állítja elő” | `Produces` | kiszámítható orákulumos funkcionál, orákulum = a szabályos érme bitjei |
| sűrűségi lemma | `exists_dense_cyl` | pozitív mértékű E-hez van [σ], amelyben E relatív mértéke > 1/2 |
| 4. tétel (b) | `thm4b` | pozitív valószínűséggel előállított sorozat kiszámítható |
| 4. tétel (b) megfordítása | `thm4b_converse` | ellenőrzés: kiszámítható x-et egy gép 1 valószínűséggel előállít |
| 4. tétel (c), második állítás | `thm4c_prob_zero`, `thm4c_prob_zero_bool` | nem kiszámítható f-et (χ-t) a gép 0 valószínűséggel valósítja meg |
| 4. tétel (c), mindkét állítás | `thm4c` | a `thm4c_not_surelyVerifiable` és a `thm4c_prob_zero_bool` együtt |

### Hetedik kör: a 14. tétel (b) része és a 15. következmény

| A cikkben | Lean-név | Megjegyzés |
| --- | --- | --- |
| paraméter nélkül Σ¹₁ halmaz / hipotézis | `Sigma11`, `Sigma11Cl` | Kleene normálalakjában: ∃z ∈ ℕ^ℕ ∀k B(·↾k, z↾k), B kiszámítható |
| hiperaritmetikus f | `Hyperarithmetic` | f gráfja Δ¹₁ (Σ¹₁ és a komplementere is Σ¹₁) |
| 14(b) bizonyításának magja | `hyperarithmetic_of_format` | ha (Φ, H) formátuma f-nek és H Σ¹₁, akkor f hiperaritmetikus |
| 14. tétel (b), első mondat | `thm14b` | |
| „eff. biztosan cáfolható ⇒ Σ¹₁”, „eff. határértékben igazolható ⇒ Σ¹₁” | `sigma11Cl_of_refutable`, `sigma11Cl_of_limitVerifiable` | |
| 14. tétel (b), „speciálisan” | `thm14b_special` | |
| ellenőrzés: 14(a) és 14(b) összhangja | `hyperarithmetic_of_arithmetic` | minden aritmetikai f hiperaritmetikus (a 14(a) formátumából) |
| univerzális Σ¹₁ halmaz, átlós halmaz | `sigma11_universal`, `not_sigma11_Dg` | |
| Kleene–Brouwer-rendezés | `kb`, `wf_iff_no_path` | fán pontosan akkor jólrendezés, ha nincs végtelen ág |
| W | `W` | φₑ totális, 0–1 értékű, és a reláció jólrendezés |
| „W nem hiperaritmetikus” | `not_sigma11_W`, `not_delta11_W`, `chiW_not_hyperarithmetic` | erősebben: W nem is Σ¹₁ |
| 15. következmény, W | `cor15` | sem Σ¹₁, sem eff. biztosan cáfolható, sem eff. határértékben igazolható H |
| Kleene O, <_O | `OK`, `KleeneO` | egyetlen induktív predikátum |
| „O sem hiperaritmetikus” | `not_sigma11_O`, `not_delta11_O`, `chiO_not_hyperarithmetic` | erősebben: O nem is Σ¹₁ |
| 15. következmény, O | `cor15_O` | mint `cor15` |

### Nyolcadik kör: a cikk számozatlan kijelentései

A független átnézés (lásd „Validálás”) öt olyan számozatlan kijelentést talált, amelyet a cikk bizonyítással együtt mond ki, de nem volt Lean-megfelelője. Ezek mind formalizálva vannak (`Remarks.lean`):

| A cikkben | Lean-név | Megjegyzés |
| --- | --- | --- |
| 12. állítás, H4 után: „a PA teljes bővítéseinek osztálya kontinuum számosságú” | `H4_card` | a 9. tétel alkalmazása H4-re |
| 12. állítás, H3 definíciója: H3 = H1 ∩ H2 = {χ_T} | `H3_eq_inter` | a Lean-definíció közvetlenül {χ_T}; tetszőleges R-re |
| 12. állítás utáni megjegyzés: H2 és H3 topologikusan zárt, nem kiszámítható módszerrel biztosan cáfolható | `H2_closed_refutable`, `H3_closed_refutable` | az effektív oldal (nem cáfolható, nem igazolható) a `prop12_H2_arith` és `prop12_H3_arith` |
| tanúsítási formátum után: „Ha f nem kiszámítható, H minden gépet kizár” | `certFormat_excludes` | tetszőleges formátumra |
| 10. következmény utáni megjegyzés: korlátlan válaszokra a 9. tétel nem érvényes | `unbounded_counterexample`, `haltTime_not_computable`, `haltTime_effSurelyRefutable` | a megállási idő sorozata: egyelemű, gépeket kizáró, effektíven biztosan cáfolható hipotézis |
| (ellenőrzés) W és O nem triviális | `zero_mem_W`, `two_mem_O` | |

A H3 határértékes cáfolása a cikk nₛ-módszere (`refH3`): „igen”, ha a legkisebb rossznak látszó index létezik, és nem változott az előző lépés óta. A két irányt a `refH3_of_ne` és a `not_refH3_chiT` bizonyítja.

### Kilencedik kör: ami korábban csak szövegesen volt indokolva

A cél: a dokumentációban ne maradjon olyan matematikai állítás, amelynek nincs gépi bizonyítása. Az alábbiak mind bizonyítva vannak:

| A cikkben / a dokumentációban | Lean-név | Fájl | Megjegyzés |
| --- | --- | --- | --- |
| 13. állítás bizonyítása: „Tarski (1936) tétele szerint az aritmetikai igazság nem definiálható” | `tarski_undefinability`, `tarski_TA_not_definable` | `Undefinability.lean` | nincs τ(x) formula, amelyre minden σ mondatra τ(⌜σ⌝) ⇔ σ; a diagonális függvény primitív rekurzív, gráfja definiálható |
| 2.4.: „a biztosan igazolható hipotézisek topologikusan pontosan a nyílt halmazok” | `surelyVerifiable_iff_isOpen` | `Background.lean` | mindkét irány (korábban csak az egyik) |
| 2.4.: a topologikus korlátok az effektív módszerekre is érvényesek | `surelyVerifiable_of_eff`, `limitVerifiable_of_eff` | `Background.lean` | |
| 2.5.: „a Π⁰₁-osztályok pontosan a kiszámítható fák ágainak halmazai” | `pi01_iff_tree` | `Background.lean` | `treeOf`: a kezdőszeletekre lezárt fa |
| 2.5.: „léteznek nem üres Π⁰₁-osztályok kiszámítható elem nélkül” | `exists_pi01_no_computable` | `Background.lean` | H4 fája |
| 4.4.: „a 7. lemma … ℕ^ℕ-ben is érvényes”; „egy Π⁰₁-osztály … effektíven biztosan cáfolható” | `lemma7a_N`, `lemma7b_N`, `effSurelyRefutableN_iff_pi01` | `Background.lean` | tetszőleges `Primcodable` ábécére |
| 10. következmény utáni megjegyzés: a 8. lemma és a 9. tétel tetszőleges véges ábécére | `Alphabet.lemma8_fin`, `Alphabet.thm9_limit_fin`, `Alphabet.thm9_refutable_fin` | `FiniteAlphabet.lean` | a {0, …, k−1} ábécét egy-forró blokkokkal a Cantor-térbe kódoljuk; a kódolás és visszafejtése kiszámítható |
| 3. tétel, KC bithosszal | `Chaitin.thm3_bits`, `Chaitin.thm3_bits_data` | `Chaitin.lean` | `KCbit x` = a legrövidebb program kódjának bithossza; a kódszámos változatból következik |
| 11. lemma tetszőleges kiszámítható Π₁-felsorolásra | `Pi1Enum.lemma11a`, `Pi1Enum.lemma11b` | `Enumerations.lean` | `Pi1Enum`: kiszámítható, minden tagja Π₁, minden Π₁-mondatot felsorol; a konkrét felsorolás is ilyen (`psiEnum`) |
| 12. állítás H1, H2 (mind a négy oszlop), H3 tetszőleges kiszámítható Π₁-felsorolásra | `Pi1Enum.prop12_H1`, `Pi1Enum.prop12_H2`, `Pi1Enum.prop12_H3` | `Enumerations.lean` | primitív rekurzív R-et építünk, amelyre `Tset R` pontosan az igaz ψ'ₙ indexei (`Tset_R`); H2 4. oszlopa általános diagonális lemmából (`not_effLimitVerifiable_of_tot`) |
| „Π₁-mondatok kvantorblokkja egy ∀-ra vonható össze” | `pi1_block`, `Pi1Enum.exists_index_block` | `Enumerations.lean` | ∀x₁…∀xₖ δ ⇔ ∀x (∀x₁ ≤ x … ∀xₖ ≤ x δ); párosító függvény sem kell |
| H5: „ez csak átnevezés” (σ-felsorolás, egy számba kódolt pár) | `SentEnum.H5P_eq_singleton`, `prop13_refutableP`, `prop13_excludesP`, `prop13_formatP`, `thm14aP` | `Reindexing.lean` | tetszőleges kiszámítható, ismétlés nélküli, minden mondatot felsoroló σ-ra; a pár kódja 2w + t; kiszámítható átindexelés a kezdőszeleteken |
| 12. állítás H4 sora a σ-felsorolással | `SentEnum.prop12_H4P`, `SentEnum.H4P_card` | `Reindexing.lean` | |
| (ellenőrzés) van ilyen felsorolás | `sentEnumStd` | `Reindexing.lean` | a mondatkódok növekvő sorrendben |
| „W és O Π¹₁-teljes” (korábbi megjegyzés) | `pi11_hard_W`, `pi11_hard_O` | `Hyp3.lean` | a kilencedik körben csak a nehézség (minden Π¹₁ halmaz kiszámítható függvénnyel visszavezethető W-re és O-ra); a Π¹₁-beliség a tizenegyedik körben készült el (`pi11_complete_W`, `pi11_complete_O`, `Pi11Complete.lean`). |

A kör során talált hibák és javításaik:

- `Undefinability.lean` két kongruencia-lemmát a `Prop12H4.lean`-nel azonos néven definiált (a fájlok külön lefordultak, a gyökérmodulban ütköztek); a duplikátumot töröltük, a meglévőt használjuk.
- A jelentés több helyen bizonyítás nélküli állítást tett: „ez csak átnevezés” (H5), „ℕ-nel primitív rekurzívan izomorf” (válaszpár), „egy kvantorra vonható össze” (Π₁-blokk), „csak egy kiszámítható átindexelésben tér el” (Π₁-felsorolás, mondat-felsorolás), „a nem-hiperaritmetikusság minden elfogadható számozásra igaz” (O), „Π¹₁-teljesek” (W, O), „a két modell egyenértékű” (`Code` és Turing-gép), „minden orákulumos gép ilyen alakba írható” (use-elv). Az első négy most bizonyítva van; a többi át van fogalmazva definíciós választássá vagy kifejezett irodalmi hivatkozássá, lásd az eltéréseknél és az „Ami nincs formalizálva” részt.

### Tizedik kör: Kleene normálforma-tétele, a Suslin–Kleene-tétel, PA-ekvivalencia

A kilencedik kör után két definíciós választás maradt csak irodalmi hivatkozással alátámasztva (a Σ¹₁ és a hiperaritmetikus fogalom), és egy kalkulusválasztás (PA). Mindhárom bizonyítva van. Új fájlok: 12, kb. 5100 sor.

**Kleene normálforma-tétele** (`NormalForm1.lean`, `NormalForm2.lean`, névtér `Describability.Normal`).

| Állítás | Lean-név | Megjegyzés |
| --- | --- | --- |
| a másodrendű aritmetika nyelve és szemantikája | `STerm`, `SForm`, `SForm.Sat` | szám- és függvényváltozók (de Bruijn-indexek), 0, S, +, ·, függvényalkalmazás, =, <, ¬, ∧, ∃x, ∃f |
| Σ¹₁-formula | `IsSigma11F` | ∃f₁…∃fₖ φ, φ aritmetikai (függvényváltozó szabadon szerepelhet, függvénykvantor nem) |
| Kleene normálforma-tétele, A ⊆ ℕ | `kleene_normal_form` | `Sigma11 A` ⇔ A definiálható Σ¹₁-formulával |
| ugyanez viselkedéshalmazra, H ⊆ ℕ^ℕ | `kleene_normal_form_cl` | a viselkedés szabad függvényváltozó |
| hiperaritmetikus ⇔ gráfja és komplementere Σ¹₁-formulával definiálható | `hyperarithmetic_iff_formula` | |

Módszer. (⇐) A formula szerkezete szerinti indukció egy zártsági kalkulussal: `Op` a „kiszámítható, véges sok kezdőszeletből eldönthető” relációk, `S11` a ∃z ∀n Op alakúak. `S11` zárt ∧, ∨, ∃x, ∀x (a függvényeket egyetlen kódolt függvénybe fűzve) és ∃f szerint, a végén `S11.normal` visszaadja a ∃w ∀k B(·↾k, w↾k) alakot. (⇒) A normálalak kiszámítható mátrixát az aritmetizálás (`Arith.lean`) reprezentálhatósági tételével formulába írjuk; a kezdőszeletek kódját további függvényváltozók adják (`exists_formula_normal`).

**A hiperaritmetikus hierarchia és a Suslin–Kleene-tétel** (`Hyperarithmetic1`–`5.lean`, névtér `Describability.Hyper`).

| Állítás | Lean-név | Megjegyzés |
| --- | --- | --- |
| <_O jólfundált | `wf_ltO` | a `Hyp3.lean` Kleene O-ján |
| relativizált ugrás, Turing-visszavezetés | `JumpSet`, `Jf`, `RecIn` | X′ = {⟨e, y⟩ : φₑ^X(y) = 1}, a `Code` programszámozással; f ≤_T X ⇔ f(n) = m ⇔ ∃L D(n, m, X↾L), D kiszámítható |
| H-halmazok | `Hs`, `Hs_one`, `Hs_two_pow`, `Hs_lim` | <_O szerinti jólfundált rekurzió: H(1) = ∅, H(2^a) = H(a)′, H(3·5^e) = {⟨u, v⟩ : u <_O 3·5^e, v ∈ H(u)} |
| hiperaritmetikus a hierarchia szerint | `HYP` | ∃a ∈ O, f ≤_T H(a) |
| H(a) gráfja Δ¹₁ | `hyperarithmetic_Hs` | a H(u) (u ≤_O a) család egyértelmű, lokálisan ellenőrizhető leírása (`Good`), Δ¹₁ zártsági kalkulussal |
| Suslin–Kleene, (⇐) | `hyperarithmetic_of_HYP` | |
| Σ¹₁-korlátossági tétel | `boundedness` | Σ¹₁ halmaznyi jólfundált (U-beli indexű) fa rangja egy jólfundált kiszámítható fa rangjával korlátos |
| O-jelölések a fa csúcsaihoz | `N3_mem_O`, `child_ltO`, `Hs_N_slice` | rekurziótétellel; a csúcs jelölése a gyerekeiénél nagyobb, és H-ja tartalmazza a gyerekek H-ját |
| effektív transzfinit rekurzió | `etr_claim` | egy második rekurziótétellel kapott e* indexre a rangösszevetés minden τ csúcsra kiolvasható H(N(t, τ))″-ből |
| Suslin–Kleene, (⇒) | `HYP_of_hyperarithmetic` | |
| **Suslin–Kleene-tétel** | `suslin_kleene` | `Hyperarithmetic f ↔ HYP f` |

A (⇒) irány menete: f G gráfja Δ¹₁; Gᶜ univerzális Σ¹₁-alakjából k ∈ G ⇔ T_{p(k)} jólfundált. A korlátossági tétel ad egy jólfundált T_q-t, amelyre k ∈ G ⇔ rang(T_{p(k)}) ≤ rang(T_q) (`E`). Ez a reláció T_q mentén rekurzív (`E_iff`: Π⁰₂ a gyerekekre), így a csúcsokhoz rendelt O-jelölések H-halmazaiból effektív transzfinit rekurzióval kiszámítható. Végül f ≤_T H(2^2^N(1, ∅)).

**A PA-kalkulus egyenértékűsége a tankönyvi PA-val** (`PAEquiv1`–`5.lean`, névtér `Describability.PAEquiv`, 111 tétel).

| Állítás | Lean-név | Megjegyzés |
| --- | --- | --- |
| tankönyvi Hilbert-PA | `HProv` | Łukasiewicz A1–A3 és ∧-sémák, kvantoraxiómák (∀-példányosítás, ∀ és →, ∃ ⇔ ¬∀¬), egyenlőség (reflexivitás, Leibniz), Q1–Q6, a < definíciója (x < y ↔ ∃z x + Sz = y), indukciós séma; szabályok: MP, Gen |
| Kalmár-lemma, dedukciótétel | `PAEquiv1.lean` | |
| a `PA2.lean` L1–L3 axiómái levezethetők a Hilbert-PA-ban | `prov_ltDef`, `hprov_baseAx` | indukcióval |
| **főtétel** | `pa_equivalence` | minden σ mondatra `HProv σ ↔ Prov [σ]` |
| formulákra és szekventekre | `hprov_iff_prov`, `prov_iff_hs` | |
| ellenőrzés | `hprov_zero_add`, `hprov_two_add_two`, `hprov_delta0` | |

A kör során talált hibák és javításaik:

- A `Hyperarithmetic2.lean` `dl_prop` tétele után hiányzott a `#print axioms`; pótolva (a darabszám-ellenőrzés jelezte).
- A `PAEquiv2.lean` globális `btauto` taktikamakrót definiált; ütközés elkerülésére `pa_btauto` lett a neve.
- A `Hyp1.lean` és a `PA2.lean` fejléce még azt írta, hogy a normálforma-tétel, a Suslin–Kleene-tétel és a PA-ekvivalencia nincs formalizálva; javítva, a fejlécek a bizonyító fájlokra mutatnak.

### Tizenegyedik kör: W és O Π¹₁-beli, tehát Π¹₁-teljes

A tizedik kör után ez volt az egyetlen nyitott, a cikk saját állításaihoz közvetlenül kapcsolódó pont: a Π¹₁-nehézség (`pi11_hard_W`, `pi11_hard_O`) már bizonyított volt, a Π¹₁-beliség nem. Fájl: `Pi11Complete.lean`. A Π¹₁ definíciója a korábbi (`Hyp3.lean`): a komplementer Σ¹₁ Kleene-normálalakban.

| Állítás | Lean-név | Megjegyzés |
| --- | --- | --- |
| W ∈ Π¹₁ | `pi11_W` | e ∉ W ⇔ a definíció aritmetikai része (totális, 0–1 értékű, a mezején reflexív lineáris rendezés; `WArith`) sérül, vagy ∃h ∈ ℕ^ℕ végtelen leszálló sorozat (`WDesc`, `not_mem_W_iff`); mindkettő Σ¹₁ |
| O mint legkisebb zárt halmaz | `ClosedO`, `closedO_sound`, `closedO_hO`, `not_mem_O_iff` | a h által kódolt pároshalmaz zárt az `OK` hat konstruktorára; a limesz-konstruktorok ∀f kvantora kiküszöbölhető, mert f = φₑ egyértelmű, így a zártság aritmetikai feltétel h-ra; minden zárt halmaz tartalmazza `OK`-t, és `OK` maga is zárt |
| O ∈ Π¹₁ | `pi11_O` | x ∉ O ⇔ ∃h (h zárt ∧ ⟨none, x⟩ ∉ h) |
| W Π¹₁-teljes | `pi11_complete_W` | Π¹₁, és minden Π¹₁ halmaz kiszámíthatóan visszavezethető rá |
| O Π¹₁-teljes | `pi11_complete_O` | ugyanígy |

A bizonyítás a tizedik kör Δ-kalkulusát (`Dl`, `Hyperarithmetic2.lean`) és a függvénykvantor-lemmát (`sigma11_exists_fun`) használja. Elakadás nem volt, az állítás a szokásos, teljes alakban szerepel.

### Tizenkettedik kör: a 14. tétel (b) részének megfordítása

Cél: a 14(b) megfordítása. Fájl: `Thm14Converse.lean`. A kért állítások változatlan alakban bizonyítva vannak:

```lean
theorem thm14_converse {f : ℕ → ℕ} (hf : Hyperarithmetic f) :
    ∃ (Φ : List ℕ → ℕ → Option ℕ) (H : Set (ℕ → ℕ)), CertFormat f Φ H ∧ EffSurelyRefutableN H
theorem thm14_iff {f : ℕ → ℕ} :
    Hyperarithmetic f ↔ ∃ (Φ : List ℕ → ℕ → Option ℕ) (H : Set (ℕ → ℕ)),
      CertFormat f Φ H ∧ EffSurelyRefutableN H
```

(A `thm14_iff` jobb oldalán a Φ és H típusa ki van írva; a kért `∃ Φ H, …` alakban a Lean nem tudja kikövetkeztetni a válaszok α típusát. A tartalom ugyanaz: α = ℕ, a cikk ℕ^ℕ-es ábrázolása.)

**Bizonyítás.** A `Hyperarithmetic f` definíciója szerint f gráfja Σ¹₁ Kleene-normálalakban: f(n) = m ⇔ ∃z ∈ ℕ^ℕ ∀k B((n, m), z↾k), B kiszámítható. Egy y ∈ ℕ^ℕ viselkedés y(⟨n, 0⟩)-ban értéket állít n-re, y(⟨n, k+1⟩) = zₙ(k)-ban pedig tanút ad hozzá. A hipotézis H = {y | ∀n ∀k B((n, y⟨n, 0⟩), zₙ↾k)}.

| Állítás | Lean-név | Megjegyzés |
| --- | --- | --- |
| H effektíven biztosan cáfolható | `refutable_HConv`, `MConv_prefN`, `computable_MConv` | az (n, k) sértés az y↾(⟨n, k⟩ + 1) szeleten látszik; a módszer az ⟨n, k⟩ < \|l\| párokat nézi |
| Φ kiszámítható | `computable_ΦConv` | Φ^y(n) = y(⟨n, 0⟩), amint ez a pozíció a szeleten belül van |
| H nem üres | `thm14_converse` | a valódi értékek f(n), mindegyikhez egy választott tanúval |
| y ∈ H ⇒ Φ^y = f | `thm14_converse` | y(⟨n, 0⟩)-nak van tanúja, ezért a Σ¹₁-előállítás szerint egyenlő f(n)-nel |
| Jellemzés | `thm14_iff` | ← irány: `thm14b_special` (α = ℕ) |

**Eltérés a megadott tervtől (nem elakadás).** A terv a Suslin–Kleene-tételen át (f ≤_T H(a)) egy H(u), u ≤_O a családot és tanúit kódoló Π⁰₁-szinguletont épített volna, transzfinit indukcióval az egyértelműségre. Erre nincs szükség: a formátum definíciója nem kívánja, hogy H egyelemű legyen, csak azt, hogy minden eleme f-et adja. Ehhez elég f gráfjának Σ¹₁-alakja (a Δ¹₁ másik fele, a Suslin–Kleene-tétel, a `Good`-leírás és a `wf_ltO` sem kell). A H itt nem egyelemű (a tanúk nem egyértelműek), de ez az állításon nem gyengít: a kért alak szó szerint bizonyított. Ha egyelemű, Π⁰₁-szinguletonos formátum is kell (erősebb állítás), az a terv szerinti úton külön kör lehet.

Megjegyzés: a jellemzés (a tanúsítható képességek pontosan a hiperaritmetikus függvények) ismert eredmény: Monin & Patey (2019); Kihara, Marcone & Pauly (2020), Corollary 3.3 (Π⁰₁-szingleton eleme hiperaritmetikus). A formalizálás ennek gépi ellenőrzése, nem a cikk saját eredménye; lásd az „Észrevételek” 17. pontját.

### Tizenharmadik kör: az 5.3. szakasz három továbblépési iránya

Cél: a cikk záró részében megnevezett három irány kidolgozása: (A) interaktív megfigyelés, (B) a topologikus és az effektív tesztelhetőség közötti rés, (C) Bell-típusú kiegészítő feltevések. Új fájlok: `Interactive.lean`, `Oracle.lean`, `OracleThm14.lean`, `Bell.lean`, `BellRandom.lean`. A meglévő tételek állítása nem változott.

**A címkék jelentése.** „Helyes”: gépileg bizonyított. „Ismert”: forrással. „Nem tudom, új-e”: az alább leírt keresésben nem találtunk előzményt; ez nem jelenti, hogy nincs. A keresés webes kereséssel és az elérhető teljes szövegek átnézésével készült, nem teljes körű szakirodalmi áttekintés.

#### A. irány: interaktív megfigyelés

**Az állítás természetes nyelven.** A bíró kérdez, és minden kérdését az addigi beszélgetéshez (átirathoz) igazítja. Kétféle válaszadót vizsgálunk.

1. *Emlékezet nélküli válaszadó* (ugyanarra a kérdésre mindig ugyanazt feleli). Az alkalmazkodó kérdezés semmivel sem tud többet a passzív megfigyelésnél: egy hipotézis pontosan akkor igazolható vagy cáfolható interaktívan, ha passzívan is. Ez biztosan és határértékben, tetszőleges és kiszámítható bíróra egyaránt igaz. Ezért az 1., a 2., a 9. és a 14. tétel, valamint a 10. következmény változatlanul érvényes az interaktív bíróra.
2. *Emlékező válaszadó* (a válasz az összes eddigi kérdéstől függ). A bíró pontosan a neki adott válaszsorozat tulajdonságait tesztelheti, mást nem. Az 1(a), a 2., a 9. és a 14. tétel megfelelője megmarad, a démon érvével együtt; a démon a bíró kérdezési szabályát is ismerheti. Két dolog változik:
   - Ha a „gép” a válaszadó egészét jelenti, a helyzet rosszabb: minden válaszadóhoz van nem kiszámítható, amely ugyanezt az átiratot adja. A teljes végtelen beszélgetés sem dönti el, hogy a válaszadó gép-e. Az ok az, hogy a bíró a beszélgetések fájának egyetlen ágát látja.
   - Egyetlen válaszadó sem jelölhető ki, kiszámítható sem. (Passzívan a kiszámítható χ-re {χ} biztosan cáfolható.)
3. A kudarc nem csak a nem látott ágakon múlik: a `memory_thm2` szerint akkor is fennáll, ha a kiszámíthatatlanság magában az átiratban jelenik meg. Ha a bíró a válaszadót újraindíthatja, vagyis minden ágat elérhet, a 2. tétel akkor is igaz (`rewind_thm2`).

**Hol tartalmas a bizonyítás.** Az alkalmazkodó kérdés tetszőlegesen messzire előre ugorhat, a passzív megfigyelő viszont sorban kapja a válaszokat. A passzív módszer lassítva játssza le a beszélgetést: egy újabb válasz láttán legfeljebb egy kérdéssel lép tovább, és addig vár, amíg a következő kérdés válasza megérkezik (`simT`, `stage`). Így minden szakaszt elér és egyet sem ugrik át; ez kell a határértékben való igazoláshoz.

**Lean-nevek** (`Interactive.lean`, névtér: `Describability.Interactive`): `intSurelyVerifiable_iff`, `intLimitVerifiable_iff`, `intEffSurelyVerifiable_iff`, `intEffSurelyRefutable_iff`, `intEffLimitVerifiable_iff`, `int_thm1a`, `int_thm1b`, `int_thm2`, `int_thm9`, `int_cor10`, `int_cor10_singleton`, `int_thm14_iff`; emlékezettel `memory_surely_iff`, `memory_limit_iff`, `memory_effSurely_iff`, `memory_effLimit_iff`, `memory_invisible`, `memory_global`, `memory_thm1a`, `memory_thm2`, `memory_thm9_limit`, `memory_thm9_refutable`, `memory_singleton`, `memory_thm14_iff`, `rewind_thm2`.

`#print axioms`: a felsoroltak mindegyikére `[propext, Classical.choice, Quot.sound]`. A fájl 45 tételéből 42 mindhármat használja; három segédtétel kevesebbet (`getElem?_prefN`, `runM_memoryless`: `[propext, Classical.choice]`; `length_runM`: `[propext]`).

**Címke.** Helyes; nem tudom, új-e. A bizonyítások elemiek, ezért valószínű, hogy a szakértők számára nem meglepőek.

**A keresés.** Keresések: Kelly (1996) kísérletről szóló fejezete; Angluin (1988) és a kérdezéses tanulás; Turing-teszt és nem kiszámítható válaszadó; Gasarch és Smith a kérdezéses tanulásról; alkalmazkodó és nem alkalmazkodó igazolás (Genin, Kelly). Amit találtunk:

- Kelly (1996), *The Logic of Reliable Inquiry*: a 3. fejezet („The Demons of Passive Observation”) a passzív esetet, a 14. („Experiment and Causal Inference”) a kísérletező vizsgálót tárgyalja. A fejezetek szövegéhez nem fértünk hozzá, csak a tartalomjegyzékhez. **A 14. fejezetet a cikk véglegesítése előtt érdemes megnézni: ott lehet előzmény.**
- Angluin (1988), *Machine Learning* 2(4), 319–342: tagsági és egyéb kérdésekkel való pontos tanulás. Gasarch és Smith (1992), *Journal of the ACM* 39(3), 649–674: gazdagabb kérdezési nyelv növeli a tanulóerőt. Ott a tanító az ismeretlen egészéről is válaszol, itt csak egyes értékeket ad; ezért nincs ellentmondás.
- Block (1981), *Philosophical Review* 90, 5–43: véges beszélgetés táblázatból is lejátszható. Shieber (2007), *Noûs* 41(4), 686–713: a Turing-teszt mint interaktív bizonyítás, statisztikai érvvel. Nem kiszámítható válaszadóról szóló tételt az átnézett szövegben nem találtunk.

**Eltérés a természetes nyelvtől.** A kérdések természetes számok, a válaszok a 2. és a 9. tételnél bitek (az egyenértékűségek tetszőleges kódolható ábécére szólnak). A kérdezési szabály determinisztikus és totális; a bíró minden lépésben kérdez. Véletlent használó bíró nincs a modellben. A „biztosan cáfolható” a komplementer biztos igazolhatósága. A 3–6. tétel interaktív alakja nem készült el (a feladat nem kérte).

**Mit változtat a cikkben.**

- *Turing-teszt.* Kimondható pontos állításként: „A 2. tétel nem a megfigyelés passzivitásán múlik. Nincs olyan bíró, akár gép, akár nem, aki alkalmazkodó kérdésekkel, akár határértékben is, pontosan a nem-gép válaszadókra állapodna meg az igennél.” Érdemes hozzátenni, hogy ez a fordított kérdésről szól (felismerhető-e, hogy a válaszadó *nem* gép), nem arról, hogy a gép emberinek látszik-e.
- *Dilemma.* Mindkét ága megmarad; az interakció nem kiút. Emlékező válaszadónál ki kell mondani, melyik „gép”-fogalomról van szó.
- *5.3.* Az első irány nyitott kérdésből tétellé válik. Nyitva marad a véletlent használó bíró.

#### B. irány: a topologikus és az effektív tesztelhetőség közötti rés

**Az állítás természetes nyelven.** Az x „orákulum” egy végtelen adatsor, amelyet a bíró szabadon olvashat; ha x nem kiszámítható, a bíró maga sem gép. A χ ≤_T x jelentése: χ kiszámítható x ismeretében.

1. *Topologikus = valamely orákulumra relatíve effektív.* Ami valamilyen módszerrel tesztelhető, az alkalmas orákulumos bíróval effektíven tesztelhető, és fordítva.
2. *Ami a megfigyelésből fakad.* A 2. tétel minden orákulumra igaz: a nem-gépiséget semmilyen bíró nem igazolja határértékben (`thm2_every_oracle`). Egy szinttel feljebb is ugyanez a helyzet: az „x-ből nem kiszámítható” hipotézist sem igazolja semmilyen bíró (`thm2_relativized`).
3. *Ami a bíró gépiségéből fakad.* Igen–nem válaszoknál egyetlen χ viselkedés pontosan akkor ismerhető fel x-bíróval, ha χ ≤_T x. A 9. tétel x-re relatíve is igaz.
4. *Tanúsítványokkal.* A 14. tétel korlátja a hiperaritmetikusról az „x-ben hiperaritmetikus” függvényekre tolódik. Így minden függvény tanúsítható alkalmas bíró számára, például a Kleene O felismerése is, amelyre gépi bírónak nincs formátuma.
5. *A Baire-térben* (korlátlan válaszok) a 3. pont egyenértékűsége nem igaz: a 13. állítás y* viselkedését gépi bíró is kijelöli, pedig y* nem kiszámítható. A felső korlát itt „x-ben hiperaritmetikus”.

**Csak varázsló ismerheti fel a varázslót?** Egyetlen, igen–nem válaszokkal megadott varázslónál igen: olyan bíró kell hozzá, aki maga is ki tudja számítani a varázsló válaszait. Két kivétel van. Ha a varázsló tanúsítványt is ad, gépi bíró is ellenőrizheti, egészen a hiperaritmetikus határig. Varázslók egy egész osztálya (például PA teljes, ellentmondásmentes bővítései) pedig gépi bíróval is cáfolható hipotézis. Azt viszont, hogy valaki *egyáltalán* varázsló, semmilyen bíró nem tudja igazolni.

**Lean-nevek.** `Oracle.lean`: `recFn_iff_recIn`, `exists_oracle`, `surely_iff_exists_oracle`, `refutable_iff_exists_oracle`, `limit_iff_exists_oracle`, `isOpen_iff_exists_oracle`, `thm2_every_oracle`, `thm2_relativized`, `singleton_refutable_iff`, `singleton_limit_iff`, `thm9_rel_refutable`, `thm9_rel_limit`. `OracleThm14.lean`: `hyperarithmeticIn_computable`, `hyperarithmeticIn_of_format`, `format_of_hyperarithmeticIn`, `thm14_rel_iff`, `every_function_certifiable`, `oracle_goes_beyond`, `baire_singleton`, `baire_gap`. Névtér: `Describability.Oracle`.

`#print axioms`: mind a 37 tételre (23 + 14) `[propext, Classical.choice, Quot.sound]`.

**Címke.** Helyes; ismert. Források (Moschovakis, *Descriptive Set Theory*, 2. kiadás, AMS 2009, a szövegben ellenőrizve): 3E.4. tétel (az 1. pont), 3I.2 (relativizálási elv), 3E.16 (egyelemű halmaz a Baire-térben), 4A.8 (a 14. tétel jellemzése). A 14. tétel relatív felső korlátja: Kihara, Marcone és Pauly (2020), Corollary 3.4. A 3. pont az izolált elem kiszámíthatóságának relativizált alakja (Cenzer 1999); ebben az egyenértékűségi alakban nem kerestük vissza szó szerint. A 2. és a 9. tétel relativizálása a projekt bizonyításainak rutinszerű átvitele.

**A keresés.** Moschovakis (2009) teljes szövegében a fenti tételek; Kihara, Marcone és Pauly (2020) 3. szakasza. Sacks (1990) könyvét közvetlenül nem néztük meg, csak Kihara és mtsai hivatkozásán keresztül. Kelly (1996) 6. fejezetének („The Demons of Computability”) csak a címét láttuk.

**Eltérés a természetes nyelvtől.** Az „x-ben hiperaritmetikus” definíciója Δ¹₁(x). Az x fölé épített hierarchiával való egyenértékűség (relativizált Suslin–Kleene-tétel) nincs formalizálva; orákulum nélkül igen (`Hyper.suslin_kleene`), és kiszámítható x-re a két fogalom bizonyítottan egybeesik (`hyperarithmeticIn_computable`). A `CertFormatRel`-ben a kiolvasó is használhatja x-et; a fordított irány ennél erősebb, mert ott a kiolvasó kiszámítható.

**Mit változtat a cikkben.**

- *Turing-teszt.* A bíró képességének növelése nem segít a „nem gép” általános igazolásában. Ez erősíti az A. irány állítását.
- *Dilemma.* A két ág különböző eredetű, és ezt ki lehet mondani: a „nem gép” igazolhatatlansága magából a véges megfigyelésből fakad, az egyetlen viselkedésre szóló hipotézis tesztelhetetlensége a bíró gépiségéből. Aki a másodikból nem gépi bíróval akar kilépni, annak a bíró nem-gépiségét kell feltennie, és ezzel a kérdés egy szinttel feljebb ismétlődik.
- *5.3.* A második irány ismert eszközökkel lezárható; a cikkben hivatkozásként, ne saját eredményként szerepeljen.

#### C. irány: Bell-típusú kiegészítő feltevések

**Az állítás természetes nyelven.** Két vagy három elkülönített eszköz fordulónként egy-egy kérdést kap, és egymás kérdését nem látja. A „lokális modell” minden fordulóban a múlt alapján előre rögzít egy választáblázatot. A CHSH- és a GHZ-játéknál minden ilyen táblázat veszít legalább egy kérdésen. A bemenet „kitalálhatatlan”, ha minden kiszámítható tippelő szabály, amely a korábbi kérdésekből a következőre tippel, legalább egyszer eltalálja azt. (A név arra utal, hogy a kérdést nem lehet gépi szabállyal végig *elkerülni*; a lokális gépnek éppen azt kellene előre tudnia, melyik kérdés *nem* jön.)

Három, külön kimondott feltevés mellett a nem-gépiség tanúsítható:

1. **Elkülönítés**: az eszközök lokális modell szerint válaszolnak.
2. **Kitalálhatatlan bemenet.**
3. **Minden forduló megnyerése** egy olyan játékban, amelyet egyetlen táblázat sem nyer meg minden kérdésen.

Ekkor az eszközök nem lehetnek mind gépek (`certifies_nonmachine`, `ghz_certifies`). A következtetés **determinisztikus**: minden egyes futásra igaz, nem csak 1 valószínűséggel.

- *A 2. feltevés pontos.* A CHSH- és a GHZ-játékban z-n pontosan akkor nyer minden fordulót lokális gép, ha z nem kitalálhatatlan (`chsh_iff`, `ghz_iff`).
- *Az 1. feltevés szükséges.* Az a gép, amely a teljes kérdést látja, minden fordulót megnyer (`nonlocal_machine_wins`).
- *A 2. feltevés nem ingyenes.* A kitalálhatatlan bemenet nem kiszámítható, tehát gép nem állíthatja elő. Hogy egy bemenet ilyen, határértékben sem tesztelhető (`unguessable_not_limitVerifiable`).
- *Mit nem tanúsít.* Nem a nem-lokalitást: minden bemenetsorhoz van (általában nem kiszámítható) lokális modell, amely mindig nyer (`local_nonmachine_wins`).
- *Mi figyelhető meg.* A „minden fordulót megnyernek” hipotézis effektíven biztosan cáfolható, de véglegesen sosem igazolható (`wins_refutable`). A tanúsítás tehát ugyanolyan fajta, mint a 14. tételé.

**A valószínűségi rész külön.** Ha a kérdéseket függetlenül sorsolják, és mindegyiknek pozitív a valószínűsége, akkor a bemenet 1 valószínűséggel kitalálhatatlan (`unguessable_ae`). Így 1 valószínűséggel *egyetlen* lokális gép sem nyer végig, az sem, amelyet a bemenet ismeretében utólag választanak ki (`certifies_ae`). Tisztán valószínűségi állítás a szokásos Bell-érv: egy *előre rögzített* lokális modell, akár gép, akár nem, 1 valószínűséggel veszít (`fixed_model_loses_ae`). Ez minden lokális modellt kizár, de a bemenettől függetlenül rögzítettet, és csak 1 valószínűséggel. Véges sok fordulóból egyik változat sem ad biztos igazolást, ahogy a 4. tételnél sem. A közös eloszlás feltétele nem hagyható el: ha valamelyik kérdés valószínűségeinek összege 1-nél kisebb, akkor a mindig ezt tippelő szabály pozitív valószínűséggel sohasem talál (`b19_never_hits`), és van olyan független sorsolás, amelyben minden kérdés minden fordulóban pozitív valószínűségű, a bemenet mégsem 1 valószínűséggel kitalálhatatlan (`b19_common_law_needed`).

**Lean-nevek.** `Bell.lean`: `certifies_nonmachine`, `localMachine_iff`, `local_nonmachine_wins`, `nonlocal_machine_wins`, `transcript_model`, `unguessable_not_computable`, `unguessable_bool_iff`, `wins_refutable`, `chsh_noPerfect`, `chsh_critical`, `ghz_noPerfect`, `ghz_critical`, `chsh_certifies`, `ghz_certifies`, `chsh_iff`, `ghz_iff`. `BellRandom.lean`: `unguessable_not_limitVerifiable`, `drawn_avoids_le`, `rule_hits_ae`, `unguessable_ae`, `certifies_ae`, `fixed_model_loses_ae`, `b19_never_hits`, `b19_common_law_needed`. Névtér: `Describability.Bell`.

`#print axioms`: mind a 27 tételre (17 + 10) `[propext, Classical.choice, Quot.sound]`.

**Mit bizonyítottak mások.**

| Forrás | Tartalom |
| --- | --- |
| Bendersky, de la Torre, Senno, Figueira, Acín, *PRL* 116, 230402 (2016) | Ha a bemenetet kiszámítható módon választják, a lokális dobozok előre jelezhetik, és Bell-sértést színlelhetnek („kiszámíthatósági kiskapu”). Valószínűségi megkülönböztetés, exponenciálisan kis hibával |
| Bendersky, Senno, de la Torre, Figueira, Acín, *PRL* 118, **130401** (2017) | Nem-lokális korrelációk determinisztikus, nem jelző modellje nem lehet kiszámítható. Ha kiszámítható volna, a jelzés tanulással kinyerhető; a tanuláshoz ismert időkorlát kell |
| Pironio és mtsai, *Nature* 464, 1021–1024 (2010) | Kísérlet: 42 új véletlen bit Bell-sértésből, 99%-os megbízhatósággal |
| Acín, Masanes, *Nature* 540, 213–219 (2016) | Áttekintés az eszközfüggetlen véletlenségről |
| Colbeck, Renner, *Nature Communications* 2, 411 (2011) | A szabad választás feltevése mellett a kvantumelméletnek nincs jobban jósló kiterjesztése |
| Colbeck, Renner, *Nature Physics* 8, 450–453 (2012) | Gyenge véletlenség felerősíthető, ha a korreláció egy küszöb alatt marad |
| Islam, Wehner, *Physical Review A* 86, 042109 (2012) | A kiszámíthatóság korlátozza a nem-lokális korrelációkat (a folyóiratadat másodlagos forrásból; a szöveget az arXiv:1205.1288 változatban néztük) |
| Brassard, Broadbent, Tapp, *Foundations of Physics* 35, 1877–1907 (2005); Mermin, *American Journal of Physics* 58, 731–734 (1990) | A GHZ-játékot összefonódott eszközök elvben minden fordulóban megnyerik |

**Mennyiben más ez, mint Bendersky és mtsai (2017).** Ők a megfigyelt nem-jelzésből és a Bell-sértésből indulnak ki, időkorlátot használnak, és a hipotézis nem a lokalitás. Itt a lokalitás feltevés, időkorlát nincs, a játékot minden fordulóban meg kell nyerni, cserébe a bemenetre pontos (szükséges és elégséges) feltétel adódik. Egyik eredmény sem következik közvetlenül a másikból.

**Címke.** Helyes. A kiskapu iránya (kitalálható bemeneten lokális gép nyer) lényegében ismert (Bendersky és mtsai 2016). A pontos egyenértékűség (`localMachine_iff`, `chsh_iff`, `ghz_iff`) és a feltevés tesztelhetetlensége: nem tudom, új-e.

**A keresés.** A feladatban megadott források; ezek hivatkozásai; kiszámítható lokális modell és Bell-játék; emlékezet-kiskapu (Barrett és mtsai 2002); a „kitalálhatatlan” fogalom rokonai a kiszámíthatóság-elméletben (elkerülés és jóslás: Ongay-Valverde, Tveite, *Annals of Pure and Applied Logic* 172(1), 2021). Az utóbbi rokon fogalom; azonosságot nem ellenőriztünk.

**Eltérés a természetes nyelvtől.** A fizikai feltevések a tételek hipotézisei, nem axiómák. A lokális modell csak a korábbi kérdésektől függ; a `transcript_model` mutatja, hogy a korábbi válaszok ismerete sem ad többet. A `chsh_certifies` a két eszköz közös táblázatáról, a `ghz_certifies` három külön eszközről szól. Azt, hogy kvantumeszközök a GHZ-játékot megnyerik, a Lean nem bizonyítja. Zajtűrő, statisztikai változat nincs: egyetlen elveszített forduló után a tétel nem mond semmit. Valós kísérletre ezért közvetlenül nem alkalmazható.

**Mit változtat a cikkben.**

- *Turing-teszt.* Egyetlen válaszadó kérdezése nem elég; két vagy több, bizonyíthatóan elkülönített válaszadó kell, és nem gépi kérdező.
- *Dilemma.* A pontos ár kimondható: elkülönítés, kitalálhatatlan bemenet, hibátlan nyerés. A nem-gépiség nem tűnik el, hanem a kérdezőhöz kerül: a bemenet sem kiszámítható, és ezt sem lehet megfigyeléssel igazolni. Ez egybecseng a B. irány tanulságával.
- *5.3.* A harmadik irány a feltevések felsorolásával és a Bendersky-cikkekre való hivatkozással írható le.

### Tizennegyedik kör: a véletlent használó bíró és a zajtűrő Bell-tanúsítás

Cél: a cikk 5.8. pontjában megnevezett két nyitott kérdés megválaszolása, lehetőleg pontos jellemzéssel. Új fájlok: `RandomJudge.lean`, `RandomInteractive.lean`, `BellStat.lean`, `BellStatRandom.lean`. A meglévő tételek állítása nem változott; a `Bell.lean` fejlécének egy mondata most az új fájlokra mutat. A pontszámok és a tételszámok ebben a részben a cikk jelenlegi számozását követik (4.5.: interaktív megfigyelés, 16. tétel; 4.7.: Bell-típusú tanúsítás, 19. tétel).

**Röviden.** (A) A véletlen nem segít: minden olyan bíró, amely a pénzfeldobásnál akár kicsivel is jobban teljesít, helyettesíthető véletlent nem használóval. (B) Hibátlan nyerés helyett elég, ha a nyerési arány újra meg újra meghaladja a klasszikus értéket; a bemenetre tett feltevés egyenletes kérdésekre pontos.

**Négy ponton más a válasz, mint amit a feladat várt vagy feltételezett.** Mindegyikről bizonyítás van, és arról is, mi igaz helyette:

| A feladat várakozása | Ami kiderült | Lean |
| --- | --- | --- |
| Az „igen”-nél való megállapodás tetszőleges M-re esemény | Nem: ehhez fel kell tenni, hogy minden egyes ítélet esemény | `settles_not_measurable`, helyette `measurableSet_settles` |
| Az A. kérdéshez a Kuratowski–Ulam-tétel kell | Nem kell: a rögzített időponttól „igent” mondó bíró valószínűsége a válaszok felől nézve zárt feltételt ad. (A Mathlibben a tétel nincs meg; itt nem is volna alkalmazható, mert az egyik oldalon mérték, a másikon kategória áll.) | `cutpoint_limitVerifiable` |
| A pontos jellemzés tetszőleges ν-re várható | Csak az egyenletes ν-re igaz, minden másra hamis | `stat_iff_only_uniform`, helyette `stat_iff_guess` |
| A hibátlan nyerés határértékben sem igazolható, szemben az aránnyal | Hamis: ami biztosan cáfolható, az határértékben igazolható. A különbség az, hogy a hibátlan nyerés biztosan cáfolható, az arány nem | `wins_effLimitVerifiable`, `rate_not_surely` |

**A címkék jelentése** a tizenharmadik körével azonos. „Helyes”: gépileg bizonyított. „Ismert”: forrással. „Nem tudom, új-e”: a leírt keresésben nem találtunk előzményt; ez nem jelenti, hogy nincs. A keresés webes kereséssel és az elérhető teljes szövegek átnézésével készült, nem teljes körű szakirodalmi áttekintés.

#### A. kérdés: a véletlent használó bíró

**Az állítás természetes nyelven.** A bíró a megfigyelés mellett érmét is dobhat. Egy adott válaszadó mellett ezért csak valószínűsége van annak, hogy a bíró végleg megállapodik az „igen”-nél. *Kétoldali p-igazolás*: ha a hipotézis igaz, ez a valószínűség legalább p; ha hamis, legfeljebb 1 − p. *Egyoldali p-igazolás*: ha a hipotézis hamis, a valószínűség 0.

1. *A véletlen nem ad hozzá semmit.* Legyen c tetszőleges küszöb. Az a hipotézis, hogy „a bíró c-nél nagyobb valószínűséggel megállapodik az igennél”, véletlen nélkül is igazolható határértékben. Ezért p > 1/2-re a kétoldali, p > 0-ra az egyoldali p-igazolhatóság pontosan a határértékben való igazolhatóság. Kiszámítható bíróra ugyanez igaz, kiszámítható helyettesítővel. Elég, ha a két eset valószínűsége között bármekkora egyenletes rés van.
2. *A „nem gép” hipotézis (¬K).* Kétoldalúan pontosan p ≤ 1/2-re p-igazolható, egyoldalúan semmilyen p > 0-ra. A p ≤ 1/2 eset üres: egyetlen érmedobás, a válaszadó megfigyelése nélkül, *minden* hipotézist „igazol”. Tetszőleges és kiszámítható bíróra ugyanez a küszöb.
3. *Explicit bíró.* Érdemi p-re (p > 1/2) nincs, ezért bonyolultsága sincs. Két dolog mégis létezik: a pénzfeldobó bíró p ≤ 1/2-re, és egy gyengébb értelemben vett igazoló. Van olyan **kiszámítható** bíró, amely pontosan a nem-gépeken állapodik meg **1 valószínűséggel** az „igen”-nél: véletlenszerűen választ egy programot, és azt figyeli, eltér-e tőle a válaszadó. Gép esetén a tévedés esélye 1-nél kisebb, de ennek nincs közös korlátja: minél később kerül sorra a gép programja, annál közelebb van 1-hez. Véges sok futásból ezért nem derül ki, melyik eset áll fenn. Általában az 1 valószínűséggel így igazolható hipotézisek pontosan a határértékben igazolhatók megszámlálható metszetei (Π⁰₃).
4. *Kérdező bíró.* Az emlékezet nélküli válaszadóval szemben a 16. tétel egyenértékűsége megmarad, erős alakban: minden kérdező, véletlent használó bíróhoz van passzív, amely ugyanazokra az érmedobásokra ugyanakkor állapodik meg.
5. *A 9. tétel.* p > 1/2-re megmarad: ha egy nemüres, gépet nem tartalmazó hipotézist kiszámítható, véletlent használó bíró p-igazol, akkor a hipotézis kontinuum számosságú. p ≤ 1/2-re és az 1 valószínűségű igazolásra megdől: a megállási problémát helyesen megválaszoló egyetlen viselkedést egy kiszámítható bíró 1 valószínűséggel igazolja. A 10. következmény és a 14. tétel is megmarad p > 1/2-re.

*Jelölések.* μ(…) az érmedobásokra vett valószínűség. K a kiszámítható válaszsorozatok halmaza, ¬K a komplementere. „Határértékben igazolható”: van olyan módszer, amely pontosan a hipotézis elemein mond egy idő után már mindig „igent”.

**A bizonyítás gondolata.** Rögzített N-re annak valószínűsége, hogy a bíró N-től kezdve mindig „igent” mond, egyre hosszabb kezdőszeletekből számolt, csökkenő sorozat határértéke. Hogy ez legalább q, az tehát zárt feltétel. A „c-nél nagyobb valószínűséggel megállapodik” megszámlálhatóan sok ilyen feltétel uniója, és ez éppen a határértékben való igazolhatóság. Kiszámítható bírónál a valószínűséget a véges érmesorozatok megszámlálása adja.

**Lean-nevek.** `RandomJudge.lean` (névtér: `Describability.RandomJudge`): `measurableSet_settles`, `settles_not_measurable`, `cutpoint_limitVerifiable`, `cutpoint_eff`, `limitVerifiable_of_gap`, `gap_iff`, `effGap_iff`, `twoSided_iff`, `effTwoSided_iff`, `oneSided_iff`, `effOneSided_iff`, `twoSided_trivial`, `gapSurely_iff`, `effGapSurely_iff`, `notK_no_gap`, `notK_no_cutpoint`, `twoSided_notK_iff`, `effTwoSided_notK_iff`, `oneSided_notK`, `almostSure_iff`, `effAlmostSure_iff`, `almostSure_notK`, `random_thm9`, `random_thm9_oneSided`, `random_cor10_singleton`, `thm9_fails_half`, `thm9_fails_almostSure`, `random_thm14_iff`. `RandomInteractive.lean` (ugyanabban a névtérben): `exists_passive`, `exists_interactive`, `effJudge_sim`, `exists_interactive_eff`, `intGap_iff`, `intEffGap_iff`, `intEffAlmostSure_iff`, `int_random_notK`, `int_random_thm9`.

`#print axioms`: mind a 79 tételre (58 + 21, a segédtételekkel együtt) `[propext, Classical.choice, Quot.sound]`.

**Mit bizonyítottak mások.**

| Forrás | Tartalom | Mit láttunk belőle |
| --- | --- | --- |
| Chadha, Sistla, Viswanathan, *Logical Methods in Computer Science* 7(3:22) (2011) | 3.2. lemma: valószínűségi Büchi-automatára és x-re az „elfogadás valószínűsége legalább x” halmaz G_δ. Véges automatákra ez a mi küszöblépésünk topologikus részének duálisa | teljes szöveg |
| Chadha, Sistla, Viswanathan, *Journal of the ACM* 56(5) (2009) | Véges állapotú, véletlent használó megfigyelők egy- és kétoldali hibával | kivonat |
| Pitt, *Journal of the ACM* 36(2), 383–433 (1989) | Valószínűségi induktív következtetés: tanulásnál p > 1/2 fölött a véletlen nem segít | bibliográfiai adat igazolva; a tétel szövegét nem láttuk |
| Freivalds, *Fundamentals of Computation Theory* (FCT 1979), 138–145; Kinber és Zeugmann, *Information and Computation* (1991) | Véges azonosításnál a küszöb 2/3; egyoldali hiba | Freivalds tételét csak másodlagos forrásból (Ambainis összefoglalója), a másikat csak bibliográfiai adatként láttuk |
| Genin, Kelly, TARK 2017, *EPTCS* 251, 236–250 | Statisztikai igazolhatóság topologikus jellemzése; ott a megfigyelés véletlen, nem a bíró | átnéztük |
| de Leeuw és mtsai (1956); Sacks (1963) | Amit véletlent használó gép pozitív valószínűséggel előállít, az kiszámítható. Rokon üzenet a válaszadó oldalán (4(b) tétel), nem a bíróén | a korábbi körökben feldolgozva |
| Kelly, *The Logic of Reliable Inquiry* (1996); Kechris, *Classical Descriptive Set Theory* (Springer, 1995) | Kelly: a határértékes igazolhatóság hierarchiája. Kechris: a mérték- és kategóriakvantorok | a szövegüket nem láttuk; hogy tárgyalják-e a véletlent használó bírót, nem tudjuk |

**Címke.** Minden állítás helyes. A küszöblépés topologikus része véges automatákra ismert (Chadha és mtsai 2011), a módszer szokásos. Az általános és a kiszámítható bíróra szóló jellemzés, a ¬K pontos küszöbe, az 1 valószínűségű igazolás jellemzése és a rá adott kiszámítható bíró, valamint a 9. tétel megmaradása és megdőlése: nem tudom, új-e.

**A keresés.** A feladatban megadott források; valószínűségi induktív következtetés; valószínűségi ω-automaták és megfigyelők egy- és kétoldali hibával; statisztikai igazolhatóság; véletlent használó módszer határértékben, F_σ- és G_δ-halmazok.

**Eltérés a természetes nyelvtől.** A bíró véletlenje szabályos érmesorozat; a negatív tételek (`notK_no_gap`, `notK_no_cutpoint`, `cutpoint_limitVerifiable`) tetszőleges valószínűségi mezőre is szólnak. Fel van téve, hogy minden egyes ítélet esemény; kiszámítható bírónál ez automatikus (`EffJudge.measurable`). Az emlékező válaszadót ebben a körben nem vizsgáltuk.

**Mit változtat a cikkben.**

- *4.5.* A 16. tétel után egy mondat: az egyenértékűség véletlent használó bíróra is igaz, érmedobásonként.
- *5.1. (dilemma).* A dilemma nem kerülhető meg úgy, hogy a bíró véletlent használ: minden érdemi hibakorlát mellett ugyanazok a hipotézisek igazolhatók. Csak közös hibakorlát nélkül igazolható a nem-gépiség.
- *5.8. (korlátok).* A véletlent használó bíró kérdése lekerülhet a nyitott kérdések közül. Helyette nyitva marad az emlékező válaszadó véletlent használó bíróval szemben.
- *Konklúzió.* „Sem az alkalmazkodó kérdezés, sem a bíró véletlenje nem segít” megfogalmazás bizonyított, ha a „véletlen” mellé odakerül: „1/2-nél nagyobb, közös megbízhatósággal”.

#### B. kérdés: zajtűrő, statisztikai Bell-tanúsítás

**Az állítás természetes nyelven.** A tizenharmadik kör tételeihez minden fordulót meg kellett nyerni. Most csak az számít, a fordulók mekkora hányadát nyerik meg. A viszonyítási pont a *klasszikus érték*, c(G, ν): ha a kérdéseket ν szerint sorsolják, ennyi egy előre rögzített választáblázat legnagyobb várható nyerése. Egyenletes kérdésekkel a CHSH-nál és a GHZ-nél is 3/4.

A bemenet *ν-sztochasztikus*, ha semelyik gépi tippelő nem tud a ν szerint vártnál tartósan kevesebbszer találni. A tippelő minden fordulóra kérdéseknek egy halmazát nevezi meg, és akkor talál, ha a következő kérdés ebben van. A tényleges és a várható találatszám különbsége a fordulók számához képest elhanyagolható. (Elég az egyik irányt kikötni: a komplementer halmaz adja a másikat, `stochastic_iff_tendsto`.)

1. *Tanúsítás.* Ha a bemenet ν-sztochasztikus, és egy lokális modell nyerési arányának felső határértéke nagyobb c(G, ν)-nél, akkor a modell nem kiszámítható. Minden egyes futásra igaz, nem csak 1 valószínűséggel. Elveszített fordulók megengedettek.
2. *Pontos jellemzés.* Egyenletes kérdésekkel a CHSH-ra és a GHZ-re: z-n pontosan akkor lépi túl valamely kiszámítható lokális modell a 3/4-et, ha z nem sztochasztikus. **Más eloszlásra ez nem igaz**, egyetlen nem egyenletes ν-re sem. Az ok: két különböző súlyú kérdést felcserélve a klasszikus érték nem változik, de a két eloszláshoz nincs közös sztochasztikus bemenet. Ami minden ν-re igaz: a túllépés pontosan akkor lehetséges, ha van olyan gépi szabály, amely fordulónként *egyetlen* kérdést nevez meg, és találati arányának alsó határértéke a legkisebb kérdésvalószínűség alatt marad.
3. *1 valószínűséggel.* Ha a kérdéseket függetlenül, ν szerint sorsolják, a bemenet 1 valószínűséggel ν-sztochasztikus. Így 1 valószínűséggel egyetlen gép sem lépi túl a klasszikus értéket, az sem, amelyet a bemenet ismeretében választanak ki. *Előre rögzített* lokális modellre, akár gép, akár nem, véges becslés is van: n forduló után legfeljebb exp(−ε²n/4) az esélye, hogy ε-nal meghaladja c(G, ν)-t. Ez a szokásos Bell-érv; a lokalitást zárja ki, nem a kiszámíthatóságot.
4. *A feltevés ára.* A sztochasztikus bemenet nem kiszámítható (ha egyik kérdés valószínűsége sem 1), és hogy egy bemenet ilyen, határértékben sem igazolható semmilyen módszerrel. A sztochasztikusság egyben kitalálhatatlanságot is jelent, ha minden kérdésnek pozitív a súlya.
5. *Mi figyelhető meg.* A „nyerési arány alsó határértéke nagyobb c-nél” (c racionális) effektíven igazolható határértékben, határértékben nem cáfolható, biztosan pedig sem nem igazolható, sem nem cáfolható. Várakozás szerint tehát Σ⁰₂. A tanúsító tételben szereplő *felső* határértékes feltétel határértékben sem igazolható; a bíró az erősebb, alsó határértékes változatot figyelheti meg. A „minden fordulót megnyernek” hipotézis biztosan cáfolható, és *ezért* határértékben is igazolható. A zaj ára tehát nem a határértékben való igazolhatóság, hanem a biztos cáfolhatóság elvesztése.
6. *Kvantumeszközök.* A CHSH-t legfeljebb cos²(π/8) ≈ 0,854 arányban nyerik meg, és ez elérhető (Tsirelson 1980; Cleve és mtsai 2004). Ez 3/4 fölött van, tehát a tétel feltétele elvben teljesíthető. Irodalmi hivatkozás, a Lean nem bizonyítja.

*A definíció indoklása.* A feladat javaslata a „találati arány alsó határértéke ≥ a súlyok átlaga” volt. Mivel a súlyok átlaga maga is változik a fordulókkal, a különbséget hasonlítjuk a fordulók számához; állandó átlagnál a kettő ugyanaz. Church (1940) fogalma a *kiválasztott* fordulók számával oszt, a miénk az összesével. Ritkán kiválasztott fordulók a nyerési arányt nem befolyásolják, ezért ehhez a kérdéshez ez a normálás illik, és a jellemzés erre van bizonyítva. A két fogalom viszonyát nem formalizáltuk.

**A bizonyítás gondolata.** *Pontosság.* Ha egy gépi szabály ε-nal a várható alatt marad, a hiány a véges sok kérdés egyikén is megjelenik; egyenletes súlyoknál a hibák összege fordulónként 0, ezért a többi fordulóra is található jó állandó tipp. Így egyetlen kérdést megnevező, a legkisebb súlynál ritkábban találó szabály adódik, és a CHSH-táblázat éppen azon az egy kérdésen veszít. *Nem igazolható.* A módszert enyhén torzított sorsolással vezetjük félre: a torzítás csak akkor csökken, amikor a módszer már nagy valószínűséggel „nemet” mondott. A határértékben torzítatlan sorozat 1 valószínűséggel sztochasztikus, a módszer mégis végtelen sokszor mond „nemet”.

**Lean-nevek.** Névtér: `Describability.Bell`. `BellStat.lean`: `stochastic_iff_tendsto`, `stochastic_unique`, `stochastic_unguessable`, `stochastic_not_computable`, `certify_stat`, `value_critical`, `stat_iff_guess`, `stat_iff_uniform`, `chsh_value`, `ghz_value`, `chsh_certify_stat`, `chsh_stat_iff`, `ghz_stat_iff`, `rate_effLimitVerifiable`, `rate_not_limitRefutable`, `rateSup_not_limitVerifiable`, `rate_not_surely`, `wins_effLimitVerifiable`, `wins_not_surelyVerifiable`. `BellStatRandom.lean`: `exp_moment`, `err_tail`, `err_ae`, `stochastic_ae_of_tendsto`, `stochastic_ae`, `certifies_stat_ae`, `fixed_model_tail`, `fixed_model_stat_ae`, `exists_stochastic`, `stat_iff_only_uniform`, `chsh_stat_iff_only_uniform`, `stochastic_not_limitVerifiable`, `stochastic_unif4_not_limitVerifiable`.

`#print axioms`: a 73 tételből (42 + 31, a segédtételekkel együtt) 71-re `[propext, Classical.choice, Quot.sound]`; két segédtétel kevesebbet használ (`sched_last`: `[propext]`; `sched_mono`: egyiket sem).

**Mit bizonyítottak mások.**

| Forrás | Tartalom | Mit láttunk belőle |
| --- | --- | --- |
| Bendersky és mtsai, *PRL* 116, 230402 (2016) | Ha a bemenet kiszámítható, és ismert hozzá egy időkorlát, a lokális dobozok megtanulják, és határértékben Bell-sértést mutatnak. Nyerési arányra vagy sztochasztikusságra vonatkozó pontos feltétel, illetve megfordítás nincs benne | arXiv-változat szövege |
| Bendersky és mtsai, *PRL* 118, 130401 (2017) | Nem-lokális korrelációk determinisztikus, nem jelző modellje nem lehet kiszámítható | arXiv-változat szövege |
| Senno, doktori disszertáció (Universidad de Buenos Aires) | A kiszámíthatósági kiskapu részletesen (2.2.1. tétel), a zajos megkülönböztetés, a kiszámíthatóan véletlen sorozatok szerepe a jelzésnél. Nem lektorált forrás, ezért csak a keresés részeként említjük | a 2. fejezet és kulcsszavas keresés |
| Senno, Bendersky, Figueira: Randomness and non-locality (áttekintés) | A bemenet véletlenségére vonatkozó eredmények összefoglalása; pontos feltételt nem ad | kulcsszavas átnézés; a folyóiratadatot nem ellenőriztük |
| Gill, *Foundations of Probability and Physics – 2*, Växjö Univ. Press (2003), 179–206 | Szupermartingál-becslés emlékező lokális modellre, exponenciálisan kicsi hibával | arXiv-változat szövege |
| Bierhorst, *Foundations of Physics* 44, 736–761 (2014) | Emlékező lokális modellre a nyerések száma legfeljebb a (n, 3/4) binomiális eloszlás farkával haladhat meg egy értéket. A mi exp(−ε²n/4) becslésünk gyengébb, csak a konvergenciához kell | arXiv-változat szövege |
| Zhang, Glancy, Knill, *Physical Review A* 84, 062118 (2011) | Aszimptotikusan optimális p-értékek a lokális realizmus elvetéséhez | kivonat; a folyóirat- és az arXiv-változat címe eltér |
| Cirel'son (Tsirelson), *Letters in Mathematical Physics* 4, 93–100 (1980); Cleve, Høyer, Toner, Watrous, *CCC 2004*, 236–249 | A CHSH kvantumos korlátja | az elsőnél bibliográfiai adat és kivonat; a másodiknál az arXiv-változat szövege |
| Church, *Bulletin of the AMS* 46, 130–135 (1940); Downey, Hirschfeldt, *Algorithmic Randomness and Complexity* (Springer, 2010); Nies, *Computability and Randomness* (Oxford, 2009) | Véletlen sorozat kiszámítható kiválasztási szabályokkal | bibliográfiai adat; a fogalmat másodlagos forrásokból ismerjük, a könyvek szövegét nem láttuk |
| Ki, Linton, *Fundamenta Mathematicae* 144, 163–179 (1994) | Az adott sűrűségű halmazok és a normális számok halmaza Π⁰₃-teljes. Ez a 4. pont rokona: a rögzített gyakoriság sem igazolható határértékben | kivonat |
| Islam, Wehner, *Physical Review A* 86, 042109 (2012) | Kiszámíthatóság és nem-lokális korrelációk | arXiv-változat |

**Címke.** Minden állítás helyes. Az előre rögzített modellre vonatkozó becslés és az 1 valószínűségű változat módszere ismert. A kiskapu iránya (kiszámítható bemeneten gép is sértést mutat) ismert (Bendersky és mtsai 2016). A pontos egyenértékűség egyenletes kérdésekre, ennek kizárólagossága, az egykérdéses szabállyal adott általános feltétel és a feltevés igazolhatatlansága ebben az alakban: nem tudom, új-e.

**A keresés.** A feladatban megadott források; a Buenos Aires-i csoport munkái (Senno disszertációja és az áttekintő cikk); Bell-teszt emlékező modellel és p-értékkel; Church-sztochasztikusság és jóslási arány; jóslás és dimenzió (Fortnow, Lutz, *Journal of Computer and System Sciences* 70, 570–589, 2005: rokon kérdés, a mi egyenértékűségünket a kivonatban nem találtuk); adott gyakoriságú sorozatok a Borel-hierarchiában.

**Eltérés a természetes nyelvtől.** A lokalitás és a sztochasztikusság a tételek hipotézise, nem axióma. A lokális modell a korábbi kérdésektől függ; a korábbi válaszok ismerete nem ad többet (`transcript_model`). A tanúsítás felső határértékkel szól, vagyis végtelen sok fordulóról; véges sok forduló csak előre rögzített modellre ad (valószínűségi) korlátot, gépek összességére nem. Valós kísérletre a tétel ezért továbbra sem ad véges tanúsítványt.

**Mit változtat a cikkben.**

- *4.7.* A hibátlan nyerés feltétele elhagyható. Javasolt mondat: „Ha a bemenet sztochasztikus, és az elkülönített eszközök nyerési aránya újra meg újra rögzített mértékben meghaladja a klasszikus értéket, akkor az eszközök nem gépek; egyenletes kérdésekre a CHSH- és a GHZ-játékban ez a feltevés pontos.” Így a CHSH, amelyet kvantumeszközök sem nyernek meg hibátlanul, szintén használható példa.
- *5.1. (dilemma).* A dilemma érvényben marad, a zaj nem változtat rajta: a nem-gépiség most is a kérdezőhöz kerül. A bemenet nem kiszámítható, és ez határértékben sem igazolható.
- *5.8. (korlátok).* A zajtűrés kérdése lekerülhet a nyitott kérdések közül. Ami marad: a tanúsítvány végtelen sok fordulóra szól, és a kvantumos érték elérhetősége irodalmi hivatkozás.
- *Konklúzió.* A tanúsítás ára pontosan megnevezhető: elkülönítés, sztochasztikus bemenet, és a klasszikus értéket tartósan meghaladó arány. Hibátlan nyerés nem kell. A megfigyelhetőségről szóló mondatba ez kerüljön: a hibátlan nyerés biztosan cáfolható, a tartósan magas arány csak határértékben igazolható.

### Tizenötödik kör: a „gép” irány és Kelly eredményei

Új fájlok: `RelTools.lean`, `MachineSide.lean`, `Gradual.lean`, `Lucas.lean`, `HighOracle.lean`, `OracleSupplement.lean` (84 tétel). A meglévő tételek állítása nem változott; néhány régi komment pontosabb lett. Kelly (1996), Kelly és Schulte (1995) és Pitt (1989) idézett oldalait most olvastuk; ahol a 13–14. kör azt írja, hogy a szövegüket nem láttuk, ott ez a rész az irányadó. Kelly fejezetszámai a könyv saját számai.

| Feladat | Lean-név | Állítás | Címke | Forrás |
| --- | --- | --- | --- | --- |
| A1 | `K_limitVerifiable` | Valamely (nem kiszámítható) módszer határértékben igazolja K-t. | ismert | Kelly, 3.5. példa, 55–57. o. |
| A2 | `exists_cone` | Ha a kiszámítható M minden kiszámítható sorozaton megállapodik az „igen”-nél, akkor egy véges σ minden folytatásán „igen”-t mond. | ismert eredmény változata | effektív Baire-tétel; pl. Brendle és mtsai, arXiv:1404.2839, 9. o. |
| A3 | `K_not_effLimitVerifiable` | Kiszámítható módszer K-t határértékben nem igazolja. | ismert | Kelly, 7.12., 175. o. |
| A4 | `cone_of_effLimitVerifiable` | Ha H effektíven igazolható határértékben, és K ⊆ H, akkor H egy teljes kúpot tartalmaz. | ismert eredmény változata | mint A2 |
| A5 | `same_kind` | Az x képességű bíró sem K_x-et, sem a tagadását nem igazolja határértékben; K_x-et valamely módszer igen. | ismert eredmény változata | A1, A3 és a 2. tétel relativizálva |
| B1 | `effTwoSided_K_iff` | Kiszámítható, véletlent használó bíró K-t pontosan p ≤ 1/2-re p-igazolja. | nem tudom, új-e | A3 és `effTwoSided_iff` következménye |
| B2 | `K_not_effAlmostSure` | Ilyen bíró K-t 1 valószínűséggel sem igazolja. | ismert eredmény változata | K ∉ Π⁰₃: Kelly, 7.12., 175. o. |
| B3 | `almostSure_asymmetry` | 1 valószínűséggel a „nem gép” igazolható géppel, a „gép” nem. | ismert eredmény változata | K ∈ Σ⁰₃ ∖ Π⁰₃: uo. |
| C1 | `GradVerifiable`, `EffGradVerifiable` | Fokozatos igazolás [0, 1]-beli racionális értékekkel; a kiszámítható változatban a számláló és a nevező kiszámítható. | ismert fogalom | Kelly, 3.6. pont, 66–69. o. |
| C2 | `gradual_iff_almostSure`, `effGradual_iff_almostSure` | A fokozatos igazolás ugyanaz, mint az 1 valószínűségű igazolás érmét dobó bíróval; tetszőleges és kiszámítható bíróra is. | a kapcsolatra nem találtunk előzményt; nem tudom, új-e | a fokozatos oldal: Kelly, 4.22., 113. o. és 7.9(c), 170. o. |
| D1 | `lucas` | {χ_TA} effektíven cáfolható határértékben; effektíven biztosan nem cáfolható, és effektíven határértékben nem igazolható. | ismert | Kelly, 7.13., 7.15., 7.18., 177–180. o. |
| E1 | `K_effLimitVerifiableRel_iff` | Az x orákulumú bíró pontosan akkor igazolja K-t határértékben, ha x magas fokú (x′ ≥_T ∅″). | nem tudom, új-e; nem találtunk előzményt | rokon: Jockusch (1972), arXiv:1712.05875 13. tétele nyomán |

**Ami a feladat szövegéhez képest másképp van.**

- *A4 és B2 címkéje.* A4-et a feladat „nem tudom, új-e” címkével kérte, de az effektív Baire-tétel átfogalmazása. B2 pedig az `effAlmostSure_iff` szerint éppen K ∉ Π⁰₃, és Kelly 7.12. állítása ezt is kimondja (K ∈ Σ⁰₃ ∖ Π⁰₃), nem csak A3-at.
- *A 7.13. feladat.* A3 bizonyítása közvetlen démonérv, de a feladat az erősebb K ∉ Π⁰₃-ra kér ilyet. Azt a `K_not_effAlmostSure` és az `effGradual_iff_almostSure` együtt adja (`K_not_effGradual`). A nyomtatott szöveg (188–189. o.) „not gradually refutable”-t ír; ez szó szerint nem igaz, mert K effektíven, fokozatosan cáfolható (`notK_effGradual`). Az értelme szerint „verifiable” áll ott.
- *D1.* Az „effektíven” szó lényeges: tetszőleges módszer {χ_TA}-t biztosan cáfolja (`lucas`, 4. rész), tehát határértékben igazolja is.
- *E1.* A magasság szükséges is. A bizonyítás nem használja Jockusch tételét, és az ő cikkét nem olvastuk, csak az idézetét.

**Hűségátnézés.** Három külön MI-munkamenet végezte, a REPORT.md ismerete nélkül. Először a kommentektől megfosztott Lean-kódot fordították vissza hétköznapi matematikára, és csak utána olvasták el a leírásokat. Ez nem emberi ellenőrzés. Hamis, üresen teljesülő vagy ellentmondásos feltételű tételt nem találtak. A 16., 19. és 21. eredményt a feladat és a 14. kör megnevezi; a 17., 18. és 20. sorszám pontos megfeleltetéséhez a cikk kellene, ezért a táblázat témák szerint halad.

| Állítás | Lean-név | Eredmény |
| --- | --- | --- |
| 16.: kérdező bíró = passzív bíró; 1., 2., 9., 14. tétel | `int…_iff`, `int_thm1a` … `int_thm14_iff` | egyezik |
| Emlékező válaszadó | `memory_…`, `rewind_thm2` | egyezik; a 9., 2. és 1(a) tétel igen–nem válaszokra szól, a 14. csak biztos cáfolásra (README javítva) |
| Orákulumos bíró, 2. és 9. tétel, {χ} | `…_iff_exists_oracle`, `thm2_relativized`, `thm9_rel_…`, `singleton_…_iff` | egyezik; a „tesztelhető” szó pontosítva |
| 14. tétel orákulummal | `thm14_rel_iff`, `every_function_certifiable` | egyezik |
| 15. következmény orákulummal | `oracle_goes_beyond` | eltérés: csak „van olyan f”-et mond, O-t nem nevezi meg; pótolva: `oracle_goes_beyond_chiO` |
| Baire-tér, rés | `baire_gap` | eltérés: ℕ^ℕ helyett (Bool × ℕ)^ℕ; pótolva: `baire_gap_nat` |
| 19.: Bell-tanúsítás | `certifies_nonmachine`, `localMachine_iff`, `unguessable_…` | egyezik; a README-ből hiányzott: legalább két kérdés, szabadon választható vesztő kérdés, pozitív valószínűségek |
| Statisztikai Bell-tanúsítás | `certify_stat`, `stat_iff_…`, `stochastic_…`, `rate_…` | egyezik (limsup, illetve liminf, szigorú egyenlőtlenséggel); a README-ből hiányzott: nincs 1 súlyú kérdés, c racionális, illetve 0 ≤ c < 1 |
| 21.: véletlent használó bíró | `cutpoint_…`, `twoSided_…`, `almostSure_…`, `random_…` | egyezik; `cutpoint_eff` csak racionális küszöbre szól, a 10. következmény csak {χ} igazolására; a `settles_not_measurable` nem Borel-mérhetőséget mond |
| A1–A5 | lásd fent | egyezik |
| B1–B3 | lásd fent | egyezik; a kiszámítható bíró minden érmesorozatra ad ítéletet, az 1 valószínűséggel megálló bíróra a tétel nem mond semmit |
| C1–C2 | lásd fent | egyezik |
| D1, E1 | lásd fent | egyezik; D1 két tagadó része kiszámítható módszerre szól |

**Mi nem sikerült.**

- A `paper_en.pdf` nincs a gépen, ezért az átnézés a cikk szövegével nem tudta összevetni az állításokat, csak a README és a docstringek megfogalmazásával. Ez a rész a fájl megérkezéséig nyitott.
- Rogers (1987) 327. oldalát, amelyre Kelly 7.12-nél hivatkozik, nem láttuk.
- A–E egyik bizonyítása sem akadt el, a C2 effektív fele sem.
- A `lake` 22 szint mély importláncnál veremtúlcsordulással leáll (a Lean maga nem). Ezért az új fájlok importjait úgy rendeztük, hogy a lánc rövidebb maradjon; további fájloknál erre figyelni kell.

**Mit tapasztalna egy játékos?** (A játékos a bíró; kérdésekre igen–nem válaszokat kap, és ítéletet mond.)

- *A1:* Van nyerő stratégia a „gép-e?” játékban, de olyan listát kíván, amelyet program nem tud előállítani.
- *A2:* Ha a programod minden gépet végül felismer, van olyan véges nyitány, amely után bármit elfogad.
- *A3:* Minden kiírható stratégiához van ellenfél, aki örökre becsapja vagy elbizonytalanítja.
- *A4:* Az a szabály, amely minden gépet beenged, egy nyitány után mindenkit beenged.
- *A5:* Hiába kapsz erősebb gépet: a veled egyenrangú ellenfélről sem azt nem tudod meg, hogy egyenrangú, sem azt, hogy nem.
- *B1:* Az érmedobás nem segít: nincs olyan programod, amely minden ellenfélnél a puszta tippelésnél jobb, közös eséllyel dönt jól.
- *B2:* Olyan érmés stratégiád sincs, amely minden gépnél biztosan megnyugszik, és minden másnál legalább néha nem.
- *B3:* Ugyanez a „nem gép” oldalon sikerül: ott a nem-gépeknél biztosan megnyugszol, a gépeknél nem.
- *C1:* Igen–nem helyett egy csúszkát tolsz 0 és 100% között, és akkor nyersz, ha igaz esetben 100%-hoz tart, hamis esetben nem.
- *C2:* A csúszkás és az érmés játékban pontosan ugyanazok a pályák nyerhetők meg.
- *D1:* Ha az aritmetika állítólagos tévedhetetlen ismerője hibázik, az ítéleted végül „nem”-re áll be, de sosem tudod, hogy ez már a végleges ítélet. Azt, hogy tényleg tévedhetetlen, a programod határértékben sem igazolja.

### Tizenhatodik kör: összevetés a cikk szövegével

A `paper_en.pdf` (angol nyelvű 1.0-s változat, 2026. december) megérkezett, így pótoltuk a tizenötödik körben nyitva maradt összevetést. Minden számozott állítást, a 2–4. táblázatot, a számozatlan megjegyzéseket és az A1 táblázatot néztük át. A munkát a formalizálást készítő MI és két külön MI-munkamenet végezte; az utóbbiak a kommentek nélküli állításokat és definíciókat kapták meg, a mi eredményünket nem. Ez nem emberi ellenőrzés.

Új fájlok: `PaperSupplement.lean` (14 tétel) és `ChaitinOptimal.lean` (5 tétel). Meglévő tétel állítása nem változott.

| Állítás | Eredmény | Pótlás |
| --- | --- | --- |
| 1., 2., 5., 6. tétel; 7., 8. lemma; 9. tétel | egyezik (az 5. és a 6. a cikknél általánosabb) | – |
| 3. tétel | eltérés: a kód bithossza nem bizonyítottan a szokásos KC (konstans erejéig sem) | `thm3_optimal`, `thm3_optimal_data`, `optimal_univ` |
| 4. tétel, 10. következmény | egyezik; a cikkből hiányzik: f értékei 0 és 1 | – |
| 11. lemma | egyezik; a felsorolhatóság nem volt külön kimondva | `lemma11_compl_re` |
| 12. állítás | mind a 16 cella egyezik; H4-nél a cikkből hiányzik: ismétlés nélküli felsorolás | – |
| 13. állítás | egyezik | – |
| 14. tétel | egyezik; az utolsó bekezdés határértékes és Σ¹₁ esete nem volt külön kimondva | `thm14_iff_limit`, `thm14_iff_sigma11` |
| 15. következmény | egyezik | – |
| 16., 17. tétel | egyezik; a 17. utáni mondatból a határértékes 14. tétel hiányzott | `memory_thm14_iff_limit` |
| 18. állítás | egyezik; (e)-ben y* nem volt megnevezve; (c) utolsó mondata csak relativizált feltétellel igaz | `baire_gap_yStar` |
| 19. tétel | (a), (b), (e) véges sok kérdésre és válaszra egyezik; (c) és (d) a cikkben leírt formában hamis | `local_wins_iff`, `local_wins_fails`, `unguessable_one_question` |
| 20. tétel | egyezik; (e) tagadó részeinél a cikkből hiányzik: megnyerhető és elveszíthető forduló | – |
| 21. tétel | egyezik; a teljes 10. következmény nem volt kimondva | `random_cor10` |
| 3. táblázat | hat „nem” cellának nem volt saját tétele | `rateSup_not_surely`, `unguessable_not_surely`, `stochastic_not_surely` |
| 4. táblázat | egyezik | – |
| A1 táblázat | mind a 122 név létezik | – |

A cikkhez javasolt szövegmódosítások az „Észrevételek a cikk szövegéhez” rész 17–28. pontjában vannak.

**A GitHub-ellenőrzés hibája.** A tizennegyedik kör óta minden CI-futás elbukott, és ezt az előző jelentések nem jelezték. Az ok nem a bizonyításokban volt. A Lake az „imports `Mathlib` … module system” figyelmeztetést az importgráf minden útvonalán megismétli; ez ennél a projektnél több mint 10⁸ sor, 23 GB napló, és a GitHub gépe ebbe belehalt. A `lakefile.toml` `allowNonModules = true` sora kikapcsolja a figyelmeztetést; a fordítást nem érinti. A tizenötödik körben leírt veremtúlcsordulás ezzel a beállítással nem jelentkezett: egy 40 szint mély próbalánc is lefordult, így az importok mélységére már nem kell figyelni. A `verify.sh` 6. lépése korábban üres névlistára is „OK”-t írt; most hibát jelez.

**Git-előzmények.** Három forrásmű PDF-je (Pitt, Kelly, Kelly és Schulte) rövid ideig a nyilvános előzményekben volt. A felhasználó kérésére az előzményeket átírtuk; a `8b5e360` utáni commitok azonosítója megváltozott, a fájlok tartalma nem.

### Tizenhetedik kör: a játék véges magja

Az „Ember vagy gép?” játék véges számításait Lean-definíciók adják (`GameDefs.lean`), a jelentésüket 87 tétel rögzíti (`GameCore.lean`, `Describability.Game` névtér). A `lake exe gamecore` ugyanezeket a definíciókat értékeli ki a `game/game-core.json` fájlba; a CI a kettőt összeveti. A tételeket a kernel ellenőrzi; a JSON helyessége a Lean fordítóján is múlik.

| Éj | Definíció | Tétel | A cikkben | Ugyanaz, illetve csak szemléltetés |
| --- | --- | --- | --- | --- |
| 1. | `programs`, `diagFrom` | `programs_computable`, `diagonal_differs` | 2. tétel, átlós lépés | Bármely véges programlistára igaz; az összes programra csak szemlélteti. |
| 2. | `patient`, `patternSeeker`, `whimsical` | `judges_computable`, `judge_errs` | 2. tétel (`thm2`) | A tévedés bizonyított; a játék véges szakaszt mutat belőle. |
| 3. | `slowRun`, `stuckRun` | `slow_or_stuck` | számozatlan; `MachineSide.lean` | t lépésig pontos; a K-ról szóló tételt csak indokolja. |
| 4. | `coinNum`, `coinDenominator` | `coin_dTV`, `coinDenominator_spec`, `coin_case1`–`3` | 6. tétel (`dTV`) | A 6. tétel esete érmékre, 1/20 hibával; a p értékek tizedestört-közelítések. |
| 5. | `coinTarget`, `coinOdds` | `coinSeries_odds` | 4. tétel utáni példa | Az 1/2ⁿ pontos; a 0 határértéket csak szemlélteti. |
| 6. | `treeOk`, `treeMin`, `treeCount` | `treeCount_eq`, `treeMin_eq`, `treeCount_four` | 9. tétel, 3. ábra | A bizonyítás számoló lépése 5 szintig; a kontinuum sok ághoz végtelen fa kell. |
| 7. | `small`, `smallOutput` | `small_eq_some`, `small_eq_none`, `small_values`, `small_outputs` | 3.3. pont | A nyolc futás pontos (a 6. programról csak: 2000 lépésig nem áll meg); Chaitin tételét csak szemlélteti. |
| 8. | `ticketShare` | `ticket_bound`, `ticket_greatest` | 21. tétel, B.10 | Minden N-re igaz; a végtelen sok programot csak szemlélteti. |
| 9. | `squareAndCube`, `leastDivisor`, `primeFailure` | `witness_square_cube`, `witness_factor`, `witness_residue`, `witness_prime` | 13. állítás | A négy tény teljes; a 13. állítás minden mondatról szól. |
| 10. | `promises` | `promises_correct`, `promises_H4` | 12. állítás | A nyolc érték a valódi H1–H4-ről szól; az összes gépről a 12. állítás. |
| 11. | `transcript` | `transcript_order`, `transcript_eq_run` | 16. tétel | Bármely sorrendre igaz; a 16. tétel az alkalmazkodó kérdezést is lefedi. |
| 12. | `bookDiagonal` | `bookDiagonal_notMem` | 2. tétel, 4.6. pont | Minden véges könyvre igaz; a végtelenre: `thm2_every_oracle`. |
| 13. | `chshWin`, `chshCount` | `chsh_max`, `chsh_value_eq` | 20. tétel (`chsh_value`) | A 3/4 pontosan a 16 eset legjobbja; a hosszú játékról a 20. tétel szól. |
| 14. | `chshLoser` | `chshLoser_spec` | 19–20. tétel (`chsh_critical`) | A négy eset pontos; a tippelő gépről a 20. tétel szól. |

**Kimaradt vagy korlátozott.** Kért tétel nem maradt ki. A 3. éjszaka mondata szó szerint nem teljesíthető (ami minden t-ig egyezik az elakadttal, az maga az elakadt), ezért a tétel minden t-hez külön futást ad. A `promises` nyolc értéke beírt állandó, mert H1–H4 nem eldönthető; a tétel mindegyiket igazolja. A 11. éjszakához a feladat nem adott válaszadót; a példában a 4. program felel.

**Összevetés a játék kódjával.** A JavaScriptet csak a definíciók és a tételek után olvastuk; a definíciókban azóta csak komment és tördelés változott. A játék függvényeit böngészőben futtattuk: minden közös érték egyezik (a 4. éjszakán 10⁻¹⁴-nél kisebb kerekítési hibával). A 3., 11. és 12. éjszakának nincs rögzített adata a játékban. Eltérő módszer:

- *4.:* a játék nevezőnként csak a p-hez legközelebbi két számlálót próbálja, a Lean mindet; az eredmény ugyanaz (4/13, 5/12, 18/25).
- *6.:* a játék csak a 4 elemű halmazokat sorolja fel (128 jó), azt nem ellenőrzi, hogy kisebb nincs; ez most bizonyított. Az üres halmazt a Lean kizárja, a játék függvénye nem.
- *14.:* minden kérdéspárhoz két jó válasz-pár van; a JSON az elsőt adja.

**Ellentmondás a cikkel (nem igazítottuk össze).** A 6. program a cikk 2. ábráján „bits of π”, a játékban „a π jelei”. Valójában a π törtrészének első 64 kettes számjegye *ismételve*, tehát a folytatása már nem π. Javaslat a játékba: „a π első 64 jele, ismételve”.

### Tizenkilencedik kör: a megjelent cikk

A cikk 1.0-s változata 2026. december 29-i dátummal megjelent (doi:10.5281/zenodo.25763883). A 18. feladat csak a README-k elejét érintette (a játék linkje és borítóképe), ezért nincs külön köre. Lean-fájl ebben a körben nem változott.

**Mi változott.** Új a `CITATION.cff`, és a két README hivatkozik a DOI-ra. A README-k pontszámai a megjelent változatéi. A Lean-kommentek és e jelentés többi része a korábbi kéziratok számozását követi; a megfeleltetés a README-ben van („Pontszámok a Lean-kommentekben”). A tizenhatodik kör „1.0-s változatnak” nevezett szövege egy meg nem jelent kézirat volt. A 14(a) a megjelent cikkben a hiperaritmetikus esetet mondja ki (`thm14_converse`), nem az aritmetikusat (`thm14a`). A 16. tétel előzménye Kelly (1996) 14.9. állítása (367–368. o.); a README itt eddig azt írta, hogy előzményt nem találtunk.

**Az összevetés módja.** Az angol szöveg B.1–B.22. és C.1–C.3. pontját a formalizálást készítő MI és tőle függetlenül egy külön MI-munkamenet vetette össze a Lean-állításokkal, a magyar szöveget egy harmadik az angollal. Ez nem emberi ellenőrzés.

**Eredmény.** A 22 számozott állítás betűzött részeiben nincs érdemi eltérés; a B.19. valószínűségi változatából hiányzik egy feltétel; a 4. és a B1. táblázat minden cellájához van tétel. A C.1. és a C.3. pont 155 tételneve (és 7 névtérneve) a teljes névvel létezik, és csak a három megengedett axiómát használja. A tizenhatodik körben hiányzó nyolc feltételt a megjelent szöveg mind kimondja (A.1., A.6., A.7., B.18–B.20.).

| Hely a cikkben | Mit mond | Mit mond a Lean | Súly |
| --- | --- | --- | --- |
| B.4., B.10. | a 10. következmény erősíti a 4(c)-t | `thm4c` tetszőleges, `cor10_singleton` csak kiszámítható módszerről szól; tetszőleges módszerrel minden egyelemű hipotézis igazolható határértékben (`limitVerifiable_of_countable`) | pontatlan |
| B.13. (H3), B.22. (az igaz mondatok sorozata), 4(c) ábra | határértékben sem igazolható | csak kiszámítható módszerrel nem (`prop12_H3_arith`, `lucas`) | hiányzó „effektíven” |
| B.19., valószínűségi változat | függetlenül sorsolt kérdések, pozitív valószínűséggel | minden fordulóban ugyanaz a ν eloszlás (`unguessable_ae`); fordulónként változó eloszlásra a mondat hamis lehet | hiányzó feltétel |
| 7. táblázat, 19. tétel | kiszámítható nyerő modell pontosan akkor van, ha a kérdéssor nem kitalálhatatlan | ehhez a 19(b) feltétele is kell (`localMachine_iff`, `Critical`) | pontatlan összefoglaló |
| 3.1., a 2. tételről | van nem gép, amelyre a bíró újra meg újra „nem”-et mond | a mindig „igen”-t mondó bíróra hamis; `thm2` csak annyit mond, hogy minden bíró téved valahol | pontatlan összefoglaló |
| B.17. (b) | M véglegesen elkerüli az igent | elég, hogy M nem állapodik meg az igennél (`memory_thm2`) | a Lean erősebb |
| 3.7. | minden tétel mellett megjegyzés áll az eredetéről is | a régebbi tételek kommentje csak a cikkbeli megfelelőt adja meg | pontatlan |
| B.6. példa; 9. táblázat, tanúk sora | (1 + d_TV)/2; „nem gép” tanúkkal sem igazolható | nincs saját tétel; az első közismert, a második `thm2`-ből következik | nincs formalizálva |
| C.1. | a B1. táblázat első sora | `wins_not_surelyVerifiable`, `wins_effLimitVerifiable` nincs felsorolva | szerkesztési |

A magyar és az angol változat matematikailag ugyanazt mondja. Két hely tér el: az angol absztrakt Conclusions részéből hiányzik a magyar első mondata („A nem-gépiség egyetlen válaszadó puszta válaszaiból nem olvasható ki.”), és a 15. következmény angol szövegéből kimaradt a „with certainty”. A B.6. pontban az angol a pontosabb: a negatív tagok összege csak abszolút értékben d_TV.

### Huszadik kör: külön írt specifikáció (félbehagyva, a specifikáció nem fordul le)

**A cél.** Géppel ellenőrizhető bizonyíték arra, hogy a tárhely definíciói és tételei teljesítenek egy tőlük függetlenül írt specifikációt. Azt, hogy a specifikáció ugyanazt mondja, mint a cikk, ez nem igazolja; azt embernek kell elolvasnia.

**A befagyasztott fájlok.** A `verification/Challenge.lean` és a `verification/ambiguities.md` egy elkülönített MI-munkamenetben készült, a tárhely ismerete nélkül. Hogy az első változatot melyik modell írta, azt a szerző nem közölte. A fájlok az `a7044b6` commitban kerültek a tárhelyre, mielőtt lefordítottuk volna őket, vagy bármit bizonyítottunk volna róluk. A specifikáció írójának adott szöveg (`vak-specifikacio.md`) nincs a tárhelyen.

| Fájl | SHA-256 |
| --- | --- |
| `Challenge.lean` | `39ece2803e0ecaa60e76748a352f8fdcbe653dc3b22007c3a0b90d299a6ac264` |
| `ambiguities.md` | `c9b5a19aee89ba731bc601c66f8d794281978cec6f74b822deee3f000aea2954` |

**Az első fordítás eredménye.** A `Challenge.lean` nem fordul le (Lean 4.37.1, Mathlib v4.37.1). A hibák:

```text
129:27  failed to synthesize instance of type class  Primcodable (α × List ℕ)
184:4   failed to synthesize instance of type class  Primcodable (List (QuestionProfile d Q))
204:6   failed to synthesize instance of type class  Primcodable (List (QuestionProfile d Q))
219:29  failed to synthesize instance of type class  Primcodable (List (QuestionProfile d Q))
239:17  expected token
```

Az érintett állítások: 14., 19(a), 19(b), 21(a). A 2., 9., 10., 22(a) és 22(b) állításnál nincs hibaüzenet. A hibákat nem a Lean vagy a Mathlib verziója okozza: a két érintett Mathlib-rész a 2025. januári változatban is ugyanilyen volt. Ezért a fájlt nem módosítottuk; a javítás a specifikáció írójáé.

**A második változat.** A szerző 2026. december 30-án új változatra cserélte a két fájlt. Az `ambiguities.md` szerint GPT-6 írta, a `vak-specifikacio-v2.md` és egy visszajelzés alapján, Lean-fordító nélkül. Az új fájlok az `1b82502` commitban kerültek a tárhelyre, a fordítás előtt; az első változat az `a7044b6` commitban maradt meg.

| Fájl | SHA-256 (2. változat) |
| --- | --- |
| `Challenge.lean` | `932fa8b2d486515c7daf70b78ac154d9e91e959c5656036d31f430d5ce038659` |
| `ambiguities.md` | `24d2d3c95c29deedd9958754b4e0087054b3fc6e8ab265fa32dd05c8684e05ca` |

Ez sem fordul le:

```text
146:6   failed to synthesize instance of type class  Primcodable (AnswerTable d Q A)
199:19  failed to synthesize instance of type class  Primcodable (Bool → Bool)
213:38  failed to synthesize instance of type class  Primcodable (AnswerTable d Q A)
220:6   failed to synthesize instance of type class  Primcodable (AnswerTable 2 Bool Bool)
226:6   failed to synthesize instance of type class  Primcodable (AnswerTable 3 Bool Bool)
240:17  expected token
```

Az érintett állítások: 19(a), 19(b) (a CHSH- és a GHZ-változattal együtt) és 21(a). A 14. állításnál már nincs hibaüzenet. A hibákat most sem a verzió okozza, ezért ezt a változatot sem módosítottuk.

**Ami emiatt nem készült el:** a hidak, a `Solution.lean`, az eltérések táblázata, a Comparator futtatása a specifikáción, az ellenpróbák és a `review.json`. A tárhely és a specifikáció egyezéséről ezért ma semmilyen gépi bizonyíték nincs.

**Előkészítés.** A `lake comparator` homokozóval (bubblewrap) és a nanodával fut a fejlesztői gépen: egy játékpéldát elfogadott, az elrontott változatát elutasította.

### Huszonegyedik kör: a specifikáció 3. változata lefordul, de üres

**A bemenet.** A szerző 2026. december 30-án új `Challenge.lean` és `ambiguities.md` fájlt tett a `verification` mappába, a specifikáció írójának adott szöveggel együtt (`blind-spec-input.md`). Az érvényes 3. változat mindkét fájlja a szerző közlése szerint a Gemini 3.1 Próval készült Google Colabban, a 2. változat leírása pedig még más modellt nevezett meg. Az új `ambiguities.md` nem ír modellről. A specifikáció írója két visszajelzést kapott: a fordító hibaüzeneteit, és a cikk újraolvasandó mondatait. Megoldást nem kapott. A fájlok az `f3a1ef5` commitban kerültek a tárhelyre, a fordítás és minden bizonyítás előtt.

| Fájl | SHA-256 (3. változat) |
| --- | --- |
| `Challenge.lean` | `b7dfe5dfc44eb854909d0cd34cd003d43e636835f81524f8cc4ac84e2388ccea` |
| `ambiguities.md` | `d096e512c38f3703bc6dd9180f7b4eada6ca4c93b1a1a7b3e48ec3780f70490b` |
| `blind-spec-input.md` | `761b0c9700f5ac417a01a0ed7068f12e7814e640bb9ab2afb4315737c40ffec5` |

**Eredmény.** A fájl a tárhely verzióival (Lean 4.37.1, Mathlib v4.37.1) hiba nélkül lefordul, de a cikk állításait nem mondja ki. A tesztelhetőség négy fogalmának definíciója `True`, és a 25 állításból 18 maga is `True`. A `V3Refuted.lean` 13 tétele bizonyítja, hogy

- a négy helyőrző nem egyenértékű a tárhely fogalmaival, tehát híd nem építhető;
- hat állítás ebben az alakban hamis: 1(a), 1(b), 2., 9., 10., 22(b);
- a másik tizenkilenc üresen igaz, közte a 14., a 19(a), a 19(b), a 21(a) és a 22(a).

A cikk állításait ez nem érinti: azok a `Describability` könyvtárban bizonyítva vannak. Az összevetés részletei: `verification/differences.md`.

**Miért nincs tanúsítvány.** Próbaképpen a tizenkilenc üres állításra `trivial` bizonyítást adtunk egy ideiglenes mappában. A Comparator és a nanoda elfogadta. Egy ilyen eredmény a cikkről semmit nem mond, ezért nem került a tárhelyre. Nem készült el a `Bridge.lean`, a `Solution.lean`, a `comparator.json`, a `negative/` és a `review.json`.

**A 2. változat.** Az `1b82502` commitban lévő szöveg kimondja a kilenc fő állítást. Ideiglenes másolatban két technikai kiegészítéssel, a definíciók és az állítások szövegének módosítása nélkül lefordult. Arról, hogy ezt használjuk-e, a szerző dönt.

**Melyik modell mit csinált.**

| Munka | Eszköz és modell | Forrás |
| --- | --- | --- |
| a cikk szövege, a feladatleírások | Claude, Claude Opus 5.6 | a szerző közlése |
| a Lean-kód (híd még nincs) | Claude Code, automatikus modellválasztással: 2026. december 22-én Claude Opus 5.5, december 27. és 30. között Claude Opus 5.6 | a munkamenet naplója |
| az előzmények keresése | Gemini Deep Research, Gemini Helium modell, magas gondolkodási szint | a szerző közlése |
| a specifikáció 3. változata: a `Challenge.lean` és az `ambiguities.md` is | Gemini 3.1 Pro, Google Colabban, Lean-fordítóval | a szerző közlése |

### Huszonkettedik kör: a 2. változat hidakkal, Comparatorral és ellenpróbákkal

**A döntés.** A szerző a 3. változatot elvetette, és a 2. változatot (`1b82502`) választotta, két technikai kiegészítéssel. A 2. változat a saját leírása szerint a GPT-6 munkája, Lean-fordító és a tárhely ismerete nélkül. A kiegészítéseket nem a specifikáció írója, hanem a Claude Code (Claude Opus 5.6) írta. A visszaállítás és a kiegészítés két külön commit („Restore version 2 of the specification”, „Specification, version 4: technical additions only”).

| Fájl | SHA-256 |
| --- | --- |
| `Challenge.lean`, 2. változat | `932fa8b2d486515c7daf70b78ac154d9e91e959c5656036d31f430d5ce038659` |
| `Challenge.lean`, 4. változat (a 2. és a kiegészítés) | `7f47ca36f8c6fa00fcbc7240b5944d23012eb4cbbe5700a2cd0199c6c23b1187` |
| `ambiguities.md`, változatlan | `24d2d3c95c29deedd9958754b4e0087054b3fc6e8ab265fa32dd05c8684e05ca` |

**A kiegészítés teljes eltérése.**

```diff
 import Mathlib
 open MeasureTheory
+open scoped ENNReal
+/-- Technical addition (Claude Code, not the author of the specification): functions from a finite
+type have a `Primcodable` instance, needed to state `Computable` for answer tables. -/
+noncomputable instance primcodableFinArrow {α β : Type} [Fintype α] [DecidableEq α]
+    [Primcodable β] : Primcodable (α → β) :=
+  Primcodable.ofEquiv (Fin (Fintype.card α) → β) ((Fintype.equivFin α).arrowCongr (Equiv.refl β))
 /-!
```

Soronként:

- `open scoped ENNReal`: a specifikáció az `ℝ≥0∞` jelölést használja, amelyet a Mathlib csak ebben a névtérben ismer. Új jelentést nem ad.
- A megjegyzés két sora azt mondja meg, ki írta a kiegészítést és miért.
- `noncomputable instance …`: a `Computable M` csak akkor írható le, ha a válasznak van `Primcodable` kódolása. A helyi modell válasza egy táblázat, azaz véges típuson értelmezett függvény. Erre a Mathlib csak a `Fin n → β` alakban ad példányt. A kiegészítés ezt viszi át tetszőleges véges típusra. `noncomputable`, mert a `Fintype.equivFin` választást használ.
- `Primcodable.ofEquiv …`: a véges típust megszámozza, és a táblázatot az értékei listájával kódolja.

A kódolás megválasztása nem számít: véges típuson bármely két kódolás ugyanazokat a függvényeket teszi kiszámíthatóvá (`Bridge.computable_instance_independent`, `Bridge.localModel_instance_independent`). Definíció és állítás szövege nem változott.

**Üresség elleni próba.** A `NonVacuity.lean` 38 tétele csak a `Challenge.lean`-t és a Mathlibet használja. A tesztelhetőség minden fogalmára van hipotézis, amelyre igaz, és van, amelyre hamis; van kitalálhatatlan és nem kitalálhatatlan bemenet; van hiperaritmetikus és nem hiperaritmetikus függvény; a játékoknak, a bírónak és a mértéknek is van teljesülő és nem teljesülő példája. A `HypothesesSatisfiable.lean` 6 tétele azt mutatja, hogy az állítások feltételei egyszerre teljesíthetők. A `SpecLint.lean` a CI-ben hibát ad, ha egy definíció vagy állítás `True`, vagy azzá egyszerűsödik, vagy ha a `trivial`, az `rfl` vagy a `simp` egymagában bizonyít egy állítást. A vizsgálat a 3. változatot elutasítja.

*Kivétel.* A `chsh_game_conditions` és a `ghz_game_conditions` véges állítás, ezért a `decide`, és vele a `trivial` is bizonyítja. Az a kívánalom, hogy egyik állítás se legyen egyetlen `trivial`-lal bizonyítható, rájuk szó szerint nem teljesül. Nem üresek: mindkettőnek van hamis változata a `negative/` mappában. A vizsgálat ezt a kettőt név szerint engedi meg.

**Hidak és megoldás.** A `Bridge.lean` 53 tétele a definíciók egyenértékűségét bizonyítja; a cikk tételeit nem használja. A `Solution.lean` mind a 16 állítást levezeti. Két bizonyításban van rövid saját érvelés, mert a specifikáció valamivel többet kér, mint a tárhely tétele: a `spec_21a` a [0, 1]-en kívüli küszöböket is megengedi, a `spec_22a` pedig külön kimondja, hogy a módszer nem kiszámítható.

**Comparator.** A `comparator.json` mind a 16 állítást megadja, a három szokásos axiómával. A Comparator elfogadta a megoldást, a Lean kerneljével és a `nanoda`-val is.

**Ellenpróbák.** A `negative/` mappában 25 szándékosan elrontott változat van, minden állításhoz legalább egy: 22 az állítást, 3 egy definíciót ront el. Mind a 25-ről bizonyítottuk, hogy hamis, és a Comparator mind a 25-öt elutasította, a várt okkal.

**Eltérések.** A `differences.md` szerint hamis állítás nincs. Két helyen nem azonos a modell. A GHZ-eszközök a specifikációban csak a saját korábbi kérdéseiket látják, a tárhelyen az összeset; a tárhely tétele az általánosabb. A 21(a) specifikációja a bíró kérdéseinek mérhetőségét is megköveteli, de az állítás a kérdéseket nem használja.

**`review.json`.** Állításonként tartalmazza a cikkbeli számot, a teljes szöveget, a definíciókat a Mathlib fogalmaiig, a hidakat, a tárhely tételeit és egy angol visszafordítást. A visszafordítást a Claude Opus 5.6 külön munkamenete írta, amely csak a megjegyzések nélküli Lean-szöveget kapta meg. A projekt utasításai és egy git-állapotlista automatikusan a kontextusába kerültek; közlése szerint nem használta őket. Ez nem emberi átnézés.

**Mit tanúsít.** A tárhely definíciói egyenértékűek a specifikációéval, és a tételek bizonyítják a specifikáció állításait. Azt nem tanúsítja, hogy a specifikáció ugyanazt mondja, mint a cikk; ezt a szerző még nem vizsgálta. A specifikáció írója két visszajelzést kapott (a fordító hibaüzeneteit és a cikk újraolvasandó mondatait), megoldást nem.

**A 3. változat** fájljai a `verification/history/` mappában vannak, a CI nem ellenőrzi őket.

**Melyik modell mit csinált.**

| Munka | Eszköz és modell | Forrás |
| --- | --- | --- |
| a specifikáció 2. változata | GPT-6, Lean-fordító nélkül | `ambiguities.md` |
| a két technikai kiegészítés, a hidak, a megoldás, az ellenpróbák, az összevetés | Claude Code, Claude Opus 5.6 | a munkamenet naplója |
| a visszafordítás | a Claude Opus 5.6 külön munkamenete | a munkamenet naplója |
| a specifikáció elvetett 3. változata | Gemini 3.1 Pro, Google Colabban, Lean-fordítóval | a szerző közlése |

### Huszonharmadik kör: a szerző összevetése, licenc, Palomar

Lean-fájl ebben a körben nem változott. A korábbi körök szövege sem; ahol a huszonkettedik kör azt írja, hogy a szerző az egyezést még nem vizsgálta, ott ez a kör az irányadó.

**A szerző összevetése.** A szerző 2026. december 30-án tételenként összevetette a cikket a specifikáció köznyelvi leírásával, és mind a tíz fogalmat és mind a kilenc állítást egyezőnek ítélte. A lap változtatás nélkül bekerült: `verification/author-check.hu.md` (SHA-256 `6c5e95c6a4c5c9837dfc7fa6214e5a48d55cc74d1ebc2966b43aeb9353898be2`). A szerző a Lean-kódot nem ellenőrizte, és nem független értékelő; a leírást, amellyel a cikket összevetette, a Claude Opus 5.6 írta. A bizonyításokat és a Lean-állítások hűségét ember továbbra sem ellenőrizte. A két README és a `differences.md` megfelelő mondata ennek megfelelően változott.

**A specifikáció szerzője.** A szerző megerősítette, hogy a 2. változatot a GPT-6 írta. A README-k táblázatában a forrás: `ambiguities.md` és a szerző közlése.

**Licenc.** A szerző döntése szerint a kód licence Apache 2.0, a jogosult Lakatos Róbert, 2026. A `LICENSE` a hivatalos szöveg, változtatás nélkül (apache.org, SHA-256 `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30`). Mivel a szöveg nem változhat, a jogosult neve és az évszám a README-k „Licenc” szakaszában áll. A cikkből átvett szöveg CC BY 4.0. A `CITATION.cff` legfelső szintjén `license: Apache-2.0` áll, a cikk saját `CC-BY-4.0` sora megmaradt.

Más forrásból átvett fájlok a tárhelyen:

- `.github/workflows/create-release.yml` és `update.yml`: a Lean projektsablonjából valók. A sablon licence szintén Apache 2.0, jogosultjai a Lean szerzői. Eltérő licencű átvett fájlt nem találtunk.
- `assets/cover-hu.png`, `assets/cover-en.png`: a játék borítóképei. Nem kód, és a licencmondat nem nevezi meg őket; a licencükről a szerző dönt.
- `Challenge.lean`, `ambiguities.md` (GPT-6) és a `history/` specifikációja (Gemini): MI által a szerző megbízásából írt szövegek, saját licencmegjelölésük nincs.

**A GHZ-eszközök.** A cikk 1.1-es változatában a 19(a) kiegészül: „Mindegyik eszköz ismerheti az összes korábbi kérdést, a mostaniból azonban csak a sajátját.” Ez a `ghz_certifies` olvasata, a 2. osztályú eltérés tehát az 1.1-ben megszűnik (`differences.md`, 3.1.). Az 1.1 még nem jelent meg. A specifikáció `spec_19a_GHZ` állítása változatlan, és az 1.1-es mondatnál szűkebb: csak a saját korábbi kérdéseit használó eszközökről szól.

**Palomar.** A követelményeket 2026. december 31-én újraolvastuk (palomar-registry.org/how-to-submit és az onnan hivatkozott szabályzat, sablon és verziólista). Semmit nem nyújtottunk be.

1. *Verziók.* Támogatott. A legkisebb elfogadott Lean-verzió a v4.35.0-rc2, kizárva csak a v4.38.0-rc1 van. A 4.37.1 a megjelenítéshez támogatott verziók (v4.37.0, v4.37.1, v4.38.0-rc2) között is szerepel. A Palomar sablonja ugyanezt a Leant és a Mathlib v4.37.1-et használja.
2. *`module` fejléc.* A Palomar szerint a tárhely minden `.lean` fájljának modulnak kell lennie. `module` fejlécű fájl a mostaniakat nem importálhatja; a fordító válasza: „cannot import non-`module` Describability.Arith from `module`”. Vékony burkoló tárhely nem segít, mert a Palomar a mögötte álló tárhelyet is ugyanígy ellenőrzi. Az olcsóbb út az összes fájl átállítása. Ideiglenes másolatban mind a 103 Lean-fájlt átírtuk (`module`, `public import`, `@[expose] public section`, négy `private` elhagyása, a `SpecLintCore.lean`-ben `public meta section`). A három lefordított cél (`Describability`, `Specification`, `gamecore`) hibátlan, és a Comparator a Lean kerneljével és a nanodával is elfogadta a megoldást. Tétel állítása és bizonyítása nem változott. Az ürességvizsgálat és mind a 25 ellenpróba is rendben lefutott; a `spec-check.sh` egyetlen hibája a `review.json`-ban rögzített SHA-256 érték volt, amelyet az átírás után frissíteni kell. A teljes `verify.sh` a másolatban nem futott le. Az átírás megváltoztatja a `Challenge.lean` SHA-256 értékét, ezért a szerző engedélye kell hozzá.
3. *`formalization.yaml` és méretkorlát.* A `Challenge.lean` 294 sor és 16 729 bájt, a kötelező korlát 1000 sor és 100 KiB, a figyelmeztetési határ 300 sor és 32 KiB; a `module` fejléccel 299 sor. A `formalization.yaml` egyetlen rövid fájl. Kötelező: a projekt neve, leírása, szerzői, felelős karbantartói és licence, legalább egy arXiv-kód, a források, az MI-használat módja és az átnézés állapota. A vázlat néhány perces munka, a felelős karbantartóról, a besorolásról, valamint az MI-használat és az átnézés leírásáról a szerző dönt.

A `comparator.json` sem felel meg változtatás nélkül: a Palomar az `external_kernels` kulcsot nem fogadja el, helyette `enable_nanoda` írható. A fenti próba már ezzel a beállítással futott. A gépi követelményeken túl a Palomar szerkesztőségi szempontból is bírál: érdekes-e az eredmény kutatók számára.

**Ellenőrzés.** A `verification/verify.sh` eredménye: ALL CHECKS PASSED (1506 tétel, 4909 deklaráció, 63 modul, a nanoda 41 859 deklarációt ellenőrzött; a specifikáció 16 állítása és 25 ellenpróbája rendben).

### Huszonnegyedik kör: a specifikáció második része, első fordítás

**A feladat.** A cikk többi számozott állításához is független specifikáció és híd készüljön. A második részt a szerző közlése szerint a GPT-6 írta, a `blind-spec-input-2.md` alapján, a tárhely ismerete nélkül. A fájlok saját közlése szerint Lean-fordító nem állt rendelkezésére.

**Befagyasztás.** Változtatás nélkül, külön commitban (`33ff034`):

| Fájl | SHA-256 | Állítás | Hiba |
| --- | --- | --- | --- |
| `Challenge2.lean` | `e79d143f37523e14ba5bf498b2be51c1b507007d4eeb912b17c554326b08e81d` | 8 | 9 |
| `Challenge3.lean` | `b13c8afdbe5dd8660a4efed23a806ff7e7d96d300168a84e06b1fee072795555` | 22 | 1 |
| `Challenge4.lean` | `060e2231ccaf007df50c4c611a7bee0f4461619c0f6dd6be4f7d26c4aaf8f50c` | 15 | 19 |
| `Challenge4b.lean` | `4ab4307257f79dcfce1efc5571bf70795304255bd62199992de3f8fb18420848` | 11 | 2 |
| `ambiguities2.md` | `8c5fc04226fdea87073a3ab04e066bb12835b04eb3baf9a29bebee3c462a980c` | | |
| `blind-spec-input-2.md` | `483d3f28926e1cb4b367b6ebaa8aa96ae6156ba5e412c6088f7c9f731542cb66` | | |

**Fordítás.** Egyik fájl sem fordul le, és egyiknél sem csak `import`, `open`, `noncomputable` vagy típusosztály-példány hiányzik. Ezért egyiket sem javítottuk ki. A fordító teljes üzenetei a `fordito-uzenetek.md` fájlban vannak, értelmezés nélkül. A három későbbi fájl hibás fájlt importál; a saját üzeneteikhez a Lean az importált fájlokból mindent betöltött, amit fel tudott dolgozni. A javítás után újabb hibák is előkerülhetnek, mert a hibás definíciókra épülő helyeket a fordító most nem tudta teljesen ellenőrizni.

**Ürességvizsgálat, előzetesen.** A feldolgozható részeken 0 találat. Ez a hibás definíciókra nem mond semmit, ezért a javított fájlokon meg kell ismételni.

**Névlista.** A kért 81 névből 54 van a fájlokban és 27 a „Not done” listában. Egyik sem hiányzik mindkét helyről, és két fájlban egyik sem szerepel. Két további tétel is van: `spec_18c_limit`, `natSettledYesEvent_measurable`. A „Not done” lista:

- 2. fájl (22): `spec_3`, `spec_3_data`, `spec_4a`, `spec_4b`, `spec_4b_converse`, `spec_4c`, `spec_5`, `spec_6`, `spec_6_events`, `spec_7a`, `spec_7b`, `spec_8`, `spec_13_element`, `spec_13_excludes`, `spec_13_refutable`, `spec_13_format`, `spec_14a`, `spec_14b`, `spec_14_limit`, `spec_14_sigma`, `spec_15_W`, `spec_15_O`
- 3. fájl (3): `spec_17_thm14`, `spec_18d_O`, `spec_18e`
- 4. és 4b. fájl (2): `spec_22d`, `spec_22d_halting`

Így a 3–8., a 13. és a 15. ponthoz egyáltalán nincs specifikáció. A `Challenge4b.lean` egy megjegyzése az `ambiguities4.md` fájlra hivatkozik, ilyen nem érkezett. A `Challenge4.lean` és a `Challenge4b.lean` egyetlen fogalmat sem definiál kétszer.

**Hamis állítás.** A `spec_17_thm9` a befagyasztott alakjában hamis, mert a 9. tételt végtelen kérdésábécére mondja ki. A cáfolat: `Refuted3.lean`, `spec_17_thm9_false`. A tárhely tétele és a cikk mondata más: ott a jegyzőkönyvet egy kérdező szabály állítja elő. A Π₁-mondatok eltérő alakjával együtt a `differences.md` 6. szakasza írja le.

**Ami nem készült el.** Hidak, megoldások, Comparator-beállítások, üresség elleni példák és ellenpróbák a második részhez: ezek csak lefordult fájlhoz készülhetnek.

**Ellenőrzés.** A `verification/verify.sh` eredménye: ALL CHECKS PASSED (1506 tétel, 4909 deklaráció, 63 modul, a nanoda 41 859 deklarációt ellenőrzött; az első rész 16 állítása és 25 ellenpróbája, valamint a `Refuted3.lean` 4 tétele rendben). A második rész négy fájlja ebben nincs benne.

### Huszonötödik kör: a specifikáció második része, második változat

**A feladat.** A javított és az új fájlok befagyasztása, fordítása, összevetése az első változattal, és hidak ahhoz, ami lefordul. A második változatot a szerző közlése szerint a GPT-6 írta, a fordító első üzenetei és a cikk 1.1-es, még meg nem jelent változatának részletei alapján. A fájlok saját közlésük szerint fordító nélkül készültek. A befagyasztás commitja: `51f849d`.

| Fájl | SHA-256 | Állítás | Saját hiba |
| --- | --- | --- | --- |
| `Challenge2.lean` | `215b1e3d9dc47562b638c5097770eb2818a0132a29708a83aa3927e5c00aa145` | 8 | 2 |
| `Challenge2b.lean` | `9312b4162006cbe615603276213b5945d08bd33ae2271a73c44de60d330c7719` | 14 | 10 |
| `Challenge2c.lean` | `1741b3c6378d0525de39962c3420824d2d50f658f7319cd1692bce59247a5b08` | 10 | 4 |
| `Challenge3.lean` | `c510b4edcafff813181896b4a870d8fd772faa0f25ed4c64a00201377089eecc` | 21 | 3 |
| `Challenge3b.lean` | `73f8e02715e7c5aa450cd2b777e30c9ca005ae6def0bcf4d1742dcf5bb6e9818` | 3 | 1 |
| `Challenge4.lean` | `ef456a8f4ab2ec56f867a682fc37be394fd4576c48f904ca242e27602e9649f7` | 15 | 2 |
| `Challenge4b.lean` | `7900d0870e51ebbf30ee449188ff00ac678697809667737f012435d63a7a82ab` | 11 | 1 |
| `Challenge4c.lean` | `78a4c4fab7a4ef9cdd90ef947275d6b91a70e786e0d99113caa287697d741904` | 2 | 0 |

**Fordítás.** A `Challenge2.lean` nem fordul le, és a többi fájl mind erre épül, ezért egyik sem fordítható le. A `Challenge4c.lean` saját szövegében nincs hiba. A `Challenge2.lean`, `2b`, `3`, `4` és `4b` hibái között olyan is van, amely nem `import`, `open`, `noncomputable` vagy példány hiánya, ezért semmit nem javítottunk. A teljes üzenetek: `verification/fordito-uzenetek-2.md`.

**Hamis és üres állítások.** A `Refuted2.lean` bizonyítja: a H4 a specifikáció definíciójával üres, ezért `spec_12_nonempty` hamis; `spec_21d` hamis; és három szerkezetnek (`UniversalBinaryPrinter`, `PartialComputableIndexing`, `OracleProgramEnumeration`) nincs példánya, ezért hét állítás (`spec_3`, `spec_3_data`, `spec_15_W`, `spec_15_O`, `spec_18d_O`, `spec_22d`, `spec_22d_halting`) semmiről sem szól. Az előzetes ürességvizsgálat ezeket nem találta meg: mind a nyolc fájlra 0 találatot adott. A részletek, a két változat állításonkénti összevetése és az A.8. pont előzetes összevetése a `differences.md` 6. szakaszában vannak.

**Ami megszűnt.** A `spec_17_thm9` új alakjára a korábbi cáfolat nem vonatkozik. A Π₁-mondatok magja korlátos kvantorokat enged, ezért az MRDP-tétel már nem kell.

**Ami nem készült el.** A `visszajelzes-2-resz.md` nem érkezett meg, ezért nincs a tárhelyen, és az A.8. pont definícióit csak a specifikáció idézetei alapján vetettük össze a tárhelyéivel. Hidak, megoldások, Comparator-beállítások, nem üres példák és ellenpróbák a második részhez: egy sem, mert egyik fájl sem fordul le.

**Ellenőrzés.** A `verification/verify.sh` eredménye: ALL CHECKS PASSED. A `Describability` könyvtár nem változott (1506 tétel, 4909 deklaráció, 63 modul); a `Refuted2.lean` 7 tétele és a `Refuted3.lean` 4 tétele rendben. A második rész nyolc fájlja ebben nincs benne.

**README.** Az emberi ellenőrzésről szóló mondat a szerző szövegére változott. A CC BY 4.0 alá tartozó szövegek közé a `blind-spec-input-2.md` is bekerült, mert a cikkből való.

### Huszonhatodik kör: a specifikáció második része, a `Challenge2.lean` harmadik változata

**A feladat.** A harmadik változat befagyasztása és fordítása, megengedett technikai javítások, híd, megoldás, Comparator-beállítás és ellenpróbák mindenhez, ami lefordul; kiterjesztett ürességvizsgálat; a cikk A.8. pontjának összevetése a tárhellyel.

**Ami megérkezett.** A `Challenge2.lean` harmadik változata és az első visszajelzés (`visszajelzes-2-resz.md`, a tárhelyen `verification/blind-spec-feedback-2.md`). Nem érkezett meg a `visszajelzes-3-kor.md`, a másik hét fájl harmadik változata és az új `ambiguities2.md`. A hét fájlnak ezért továbbra is a második változata van a tárhelyen, és egyik sem fordul le.

| Fájl | SHA-256 | Commit |
| --- | --- | --- |
| `Challenge2.lean`, ahogy érkezett | `0c55cab852b90387c7fbd88aeb860c332fe8f4a007b602643bd344c1bb4567d4` | `0f6184d` |
| `Challenge2.lean`, a technikai javítás után | `06c746108ee3b82fa81a12d5305e47e84f2a0221081ba2b0f50075e82631b90e` | `7dd3536` |
| `blind-spec-feedback-2.md` | `63e39cb28fe581e75970f66896f8bae84d5bb8869edf91aceb646ce9b474937f` | `0f6184d` |

**Technikai javítás.** Egy hiba volt; a fordító üzenete: `verification/fordito-uzenetek-3.md`. A javítást a Claude Code írta, nem a specifikáció szerzője:

| Sor | Régi szöveg | Új szöveg | Indok |
| --- | --- | --- | --- |
| 131 | `termination_by sizeOf φ` | törölve | az `ArithFormula.subst` végességének bizonyítása nyitva hagyott egy célt; a két sor nélkül a Lean strukturális rekurzióként elfogadja a definíciót |
| 132 | `decreasing_by all_goals simp_wf` | törölve | ugyanaz |

A definíció egyenletei és az állítások szövege nem változott. Más fájlt nem javítottunk: a `Challenge2b.lean` hibái között olyan is van, amelyhez egy típust vagy egy állítást kellene módosítani, és a többi hat fájl erre épül.

**Eredmény.** A `Challenge2.lean` mind a 9 állítása (`spec_1a`, `spec_1b`, `nonempty_ArithmeticEnumeration`, `spec_11`, `spec_12_H1`–`H4`, `spec_12_nonempty`) bizonyítva van; a Comparator és a `nanoda` elfogadja (`comparator2.json`). Mind a 11 szándékosan elrontott változatot a Comparator elutasítja, és mind a 11 bizonyítottan hamis (`negative2/`). A hidak a `Bridge2*.lean` fájlokban vannak. A H4 biztos cáfolhatóságát a specifikáció más levezethetőség-fogalma miatt külön kellett bizonyítani (`Bridge2Diagram.lean`).

**Üresség.** Az állítások egyetlen paraméterként szereplő szerkezetének, az `ArithmeticEnumeration`-nak van példánya. A H4 már nem üres. Példák és ellenpéldák a definíciókra: `NonVacuity2.lean`. Az automatikus vizsgálat 0 találatot ad.

**Az A.8. pont.** Ahol a tárhely más alakban mondja ki a fogalmat, az egyenértékűséget a `PaperA8.lean` bizonyítja: kiszámítható törvény (egész, illetve természetes számok hányadosa), Kleene O mint a legszűkebb ilyen rendszer, az ugrás és a megállási probléma. Két megállapítás a cikk szövegéről:

1. „The field of the ordering consists of the numbers a with a ≤ a.” Nem derül ki, mi történik, ha a ≤ b igaz, de a vagy b nincs a mezőben. A két olvasat különböző halmazt ad, a 15. következmény mindkettőre igaz.
2. A 17. tétel utáni bekezdés második pontja csak 0–1 válaszokra igaz; végtelen válaszhalmazra bizonyítottan hamis (`after_thm17_second_fails`). A bekezdés ezt nem mondja ki.

A részletek a `differences.md` 6.3. és 6.4. pontjában vannak. A B.3., a B.18(c) és a B.21(d) pontosított mondatát nem tudtuk összevetni, mert a `visszajelzes-3-kor.md` hiányzik.

**Ellenőrzés.** A `verification/verify.sh` eredménye: ALL CHECKS PASSED. A `Describability` könyvtár nem változott (1506 tétel, 4909 deklaráció, 63 modul, a `nanoda` 41 859 deklarációt fogadott el). Az új fájlokban 192 tétel van (`Bridge2Syntax` 22, `Bridge2Arith` 55, `Bridge2Models` 29, `Bridge2Diagram` 44, `Solution2` 9, `NonVacuity2` 17, `PaperA8` 16), mind csak a három szokásos axiómával. A `spec-check.sh` az első rész 16 állítása és 25 ellenpróbája mellett a `Challenge2.lean` 9 állítását és 11 ellenpróbáját is ellenőrzi. A második rész másik hét fájlja ebben nincs benne.

### Huszonhetedik kör: a specifikáció második része, a többi hét fájl

**A feladat.** A 25. feladat folytatása. A szerző közölte, hogy a hét fájl tárhelyen lévő második változata a végleges, és két, a technikai listán túlmenő változtatásra engedélyt adott. A `visszajelzes-3-kor.md` a szerző döntése szerint most kimarad.

**Helyesbítés.** A huszonhatodik kör azt írja, hogy a többi hat fájl a `Challenge2b.lean`-re épül, ezért nem javítható. Ez téves volt: a hat fájl csak importálja, egyetlen definícióját sem használja.

**Javítások.** A változatlan szöveg az `51f849d` commitban van, a javított az `e84c4ff` commitban. A javításokat a Claude Code írta, nem a specifikáció szerzője. A sorszámok az `51f849d` szerinti fájlokra vonatkoznak.

| Fájl, sor | Régi szöveg | Új szöveg | Indok |
| --- | --- | --- | --- |
| `2b` (két helyen: `totalVariationPrefix`, `PrefixEventProbability`) | `∑ s in` | `∑ s ∈` | elavult jelölés |
| `2b`, 22–94 | `UniversalBinaryPrinter`, `KCExceeds`, `PrintsFiniteString`, `FiniteKCExceeds`, `ComplexityClaim`, `ComplexityFormalSystem`, `ProvesKC`, `ProvesObservedKC`, `spec_3`, `spec_3_data` | törölve | **a szerző engedélyével.** A `ComplexityClaim` nem kódolható számokkal, ezért a `ComplexityFormalSystem` nem fordul le; az univerzális gép definíciója üres |
| `2c`, 5. sor elé | – | `open Classical` | eldönthetőségi példány |
| `2c`, 14 és 75 | `def TarskiTruthBit`, `def TrueArithmeticCharacteristic` | `noncomputable def …` | a fordító kéri |
| `3`, 273–274 és 279–280 | `(J : QuestioningJudge Bool) (H : Set (MemoryRespondent Bool))` | `{A : Type} (J : QuestioningJudge A) (H : Set (MemoryRespondent A))` | **a szerző engedélyével.** A `MemoryQuestioningVerifiesWithCertainty` és a `MemoryQuestioningVerifiesInLimit` definícióját a `3b` természetes számú válaszokra is használja |
| `3b`, 5. sor elé | – | `open Classical` | eldönthetőségi példány |
| `4`, 196 és 202 | `∑ k in Finset.range n` | `∑ k ∈ Finset.range n` | elavult jelölés |
| `4b`, 39 | `exact (measurable_pi_apply 0) (measurableSet_singleton b)` | `exact measurableSet_eq_fun (measurable_pi_apply 0) measurable_const` | mérhetőségi bizonyítás egy definíción belül; az állítás szövege nem változott |
| `4c` | – | – | javítás nélkül lefordul |

| Fájl a javítás után | SHA-256 |
| --- | --- |
| `Challenge2b.lean` | `b8012f5bc02e82f02a86a362d5987f95df1dceb23e541bbaaea56b4f41810a76` |
| `Challenge2c.lean` | `07b863c693ca7cfa15e08e68424d482fa99e19a0c02f6eb9abb707a2fc0593c0` |
| `Challenge3.lean` | `5158c37204de65e45dcdcd0daed8971d7d118a29b88ef58db851dc8f53b89d09` |
| `Challenge3b.lean` | `4bc44e323fd70855bd9e701bc7d838bb87447aed61cdacd9296e6529f9829193` |
| `Challenge4.lean` | `20e61249e20d17efe9a052d8250c1d69b1ca67f643d5c20e3691f010561dc49b` |
| `Challenge4b.lean` | `dec149d69c942376cd6afb870297e1cecbd7181d4ba38fb0229208e5109492f0` |
| `Challenge4c.lean` | `78a4c4fab7a4ef9cdd90ef947275d6b91a70e786e0d99113caa287697d741904` |

**Eredmény.** A kért 81 állításból 73 bizonyítva van, a Comparator és a `nanoda` elfogadja. Ebből 8 a `Challenge2.lean` már korábban elfogadott állítása, 65 most készült el. Rajtuk kívül négy segédállítás is el van fogadva.

| Fájl | Állítás | Elfogadva | Megoldás nélkül | Ellenpróba |
| --- | --- | --- | --- | --- |
| `Challenge2b` | 12 | 12 | – | 14 |
| `Challenge2c` | 10 | 8 | `spec_15_W`, `spec_15_O` (üres) | 8 |
| `Challenge3` | 21 | 21 | – | 23 |
| `Challenge3b` | 3 | 2 | `spec_18d_O` (üres) | 3 |
| `Challenge4` | 15 | 15 | – | 21 |
| `Challenge4b` | 11 | 10 | `spec_21d` (hamis) | 14 |
| `Challenge4c` | 2 | 0 | `spec_22d`, `spec_22d_halting` (üres) | – |

Mind a 83 új ellenpróbát a Comparator elutasítja, és mind a 83 bizonyítottan hamis. Az elfogadott állítások mindegyikéhez van legalább egy.

**Hamis állítás.** `spec_21d`: a 9. tételt olyan hipotézisekre is kimondja, amelyeknek a komplementere p megbízhatósággal igazolható határértékben. Ellenpélda a 12. állítás H3 hipotézise. A cáfolat most a lefordult definíciókra szól (`Refuted4b.lean`), nem másolatra. A `spec_21d_fails`, a tétel utolsó mondata, igaz és bizonyított.

**Üres állítások.** A `PartialComputableIndexing` és az `OracleProgramEnumeration` szerkezetnek nincs példánya, ezért az öt állítás bizonyítása semmit nem tanúsítana. Az ürességet bizonyítottuk (`NonVacuity2c.lean`, `NonVacuity3b.lean`, `Empty4c.lean`), a megoldások közé nem vettük fel őket. A `spec_3` és a `spec_3_data` ugyanilyen okból üres (`Refuted2.lean`). Minden más paraméterként szereplő szerkezetnek van példánya, és a feltételek kielégíthetők.

**Amit ez a cikkről mutat.** A 3. tételről, a 15. következményről, a 18(d) állítás Kleene O-ra vonatkozó részéről és a 22(d) tételről a specifikáció nem mond semmit; ezek a tárhelyen bizonyítva vannak. A 19(c) tételnél a specifikáció is hozzáteszi a hiányzó feltételt, és bizonyított, hogy szükséges (lásd a 17. észrevételt). A 17. tétel utáni bekezdés második pontját a szerző időközben pontosította (`blind-spec-feedback-3b.md`); az új mondat egyezik a tárhely tételével.

**Ellenőrzés.** A `verification/verify.sh` eredménye: ALL CHECKS PASSED. A `Describability` könyvtár nem változott (1506 tétel, 4909 deklaráció, 63 modul, a `nanoda` 41 859 deklarációt fogadott el). Az új fájlokban 369 tétel van, mind csak a három szokásos axiómával; ehhez jön a 83 cáfolat. A `spec-check.sh` mostantól a specifikáció mind a nyolc, definíciókat tartalmazó fájlját ellenőrzi, és külön felsorolja a megoldás nélküli állításokat. Az állításonkénti táblázat a `differences.md` 6.5. pontjában van. A bizonyításokat és az összevetést a Claude Code készítette; a szerző a második részt nem vetette össze a cikkel.

### Huszonnyolcadik kör: a `Challenge5.lean`

**A feladat.** A GPT-6 egy új fájlban, a `Challenge5.lean`-ben küldte meg a hiányzó 13 állítást, a `blind-spec-feedback-4.md` végleges mondatai alapján. A feladat: fordítás a 25. feladat szűk javítási körében, híd, megoldás és ellenpróba; a hamis vagy üres állítások bizonyítása változtatás nélkül; a végleges mondatok összevetése a tárhellyel; áttekintés a cikk 22 számozott állításáról.

**Befagyasztás** (`d2b9d79`), változtatás nélkül:

| Fájl | SHA-256 |
| --- | --- |
| `Challenge5.lean` | `d8940f33fac7747af0e85ee2cdccf2dc5a339e9a3cc8f39719aff31136e5d8b7` |
| `ambiguities2.md` | `a70df0c39dea5a6c3dc138a67d64b9de818bd97dde85a36ce821313b5973c115` |
| `blind-spec-feedback-4.md` | `0a21ec79d2ec3367c9f5319c79a67cee9a4b79b3ba4276239aa8355240448eb6` |

**Fordítás.** A fájl nem fordul le: 11 hibaüzenet, változtatás nélkül a `fordito-uzenetek-4.md` fájlban. Három okuk van: egy mező neve (`notation`) a Lean kulcsszava; a `BinaryPrinter` típusnak nincs `Primcodable` példánya; az `OracleJump` eldönthetőségi példányt kér. Csak a harmadik esik az engedélyezett technikai javítások körébe, és egymagában nem elég. Ezért **egyetlen javítást sem végeztünk**, és nem készült híd, megoldás, Comparator-beállítás, ellenpróba. A munkapéldányon végzett próba szerint a három ok megszüntetése után nem marad más fordítási hiba.

**Az állítások.** A definíciók másolatán mind a 13 állításról bebizonyítottuk, hogy igaz, hamis vagy üres (`Refuted5.lean`, 37 tétel).

- *Igaz (5):* `spec_21d_thm9`, `spec_21d_cor10`, `spec_21d_thm14`; `spec_18d_O` és `spec_22d_halting`, de ez a kettő a szóban forgó halmaztól, illetve felsorolástól függetlenül igaz.
- *Hamis (6):* `spec_15_W`, `spec_15_O`, `spec_18c_refutable`, `spec_18c_limit`, `spec_21e_computable`, `spec_22d`.
- *Üres (2):* `spec_3`, `spec_3_data`.

A kilenc `nonempty_…` állításból hét igaz, a `nonempty_UniversalBinaryPrinter` hamis, a `nonempty_ComplexityFormalSystem` üres. Az okokat a `differences.md` 6.6. pontja írja le. Egyik hamis állítás sem a cikk hibája: mindegyiknél a specifikáció definíciója tér el a cikk szövegétől.

**A végleges mondatok.** Az A.8., B.3., B.15., B.18(c)–(d), B.21(d)–(e) és B.22(d) egyik mondata sem állít többet, mint amit a tárhely bizonyít (`differences.md` 6.7.). Ami eddig csak részletekben volt meg, azt az új `PaperB.lean` mondja ki (16 tétel): a 21(d) p ≤ 1 feltétele nélkül, a 21(e) minden része, a 22(d) az A.8. szerinti ugrással.

**A 22 számozott állítás.** 16-ot teljesen fednek elfogadott specifikált állítások, négyet részben (18., 19., 21., 22.), kettőt egyáltalán nem (3., 15.). A táblázat a `differences.md` 6.8. pontjában van. Az összevetés közben kiderült, hogy a 19. tétel valószínűségi változatának egy mondata („The condition of a common distribution cannot be dropped”) a tárhelyen sem volt bizonyítva. A mondat igaz, a bizonyítása a `PaperB.lean`-ben van (`b19_common_law_needed`).

**Ami nem készült el.** A régi üres és hamis állítások törlése a `2c`, `3b`, `4b` és `4c` fájlból: ennek feltétele az volt, hogy a `Challenge5.lean` minden állítása kész legyen.

**Végső számok.** Első rész: 16 elfogadott állítás, 25 ellenpróba. Második rész: 77 elfogadott állítás (a kért 81-ből 73, és négy segédállítás), 94 ellenpróba. A `Challenge5.lean`-ből a Comparator egy állítást sem fogadott el, mert nem futhatott.

**Ellenőrzés.** A `verification/verify.sh` eredménye: ALL CHECKS PASSED. A `Describability` könyvtár nem változott (1506 tétel, 4909 deklaráció, 63 modul, a `nanoda` 41 859 deklarációt fogadott el). A két új fájl 53 tétele csak a három szokásos axiómát használja. A `spec-check.sh` mostantól azt is ellenőrzi, hogy a `Challenge5.lean` mind a 22 tételével foglalkozik a `Refuted5.lean`. A bizonyításokat és az összevetést a Claude Code készítette.

### Huszonkilencedik kör: három állítás a `Challenge5.lean`-ből, a `Challenge6.lean` és a `Challenge6b.lean`

**A feladat.** (A) A `Challenge5.lean` három igaz állításának kiemelése és elfogadtatása. (B) Két tétel áthelyezése a könyvtárba a 19. tétel mellé. (C) A GPT-6 két új fájljának vizsgálata, a hátralévő tíz állítással. (D) A felváltott régi állítások kivezetése.

**Ami hiányzott.** A `visszajelzes-5.md` nem érkezett meg, ezért a `verification/blind-spec-feedback-5.md` nem készült el. A többi munkát ez nem akadályozta.

**Befagyasztás** (`9faade0`), változtatás nélkül:

| Fájl | SHA-256 |
| --- | --- |
| `Challenge6.lean` | `7abc7f7837eb7532e0f76d705e9a4d9251fae02c47a6d291312f895e232e0a63` |
| `Challenge6b.lean` | `ca19d1595ebe09e43405ed788244c7c7d4f446abb41bde622b8a150392ac78d6` |
| `ambiguities2.md` | `c08f6e7f9abf90ee04bcb5075b1cd69f2e26e73fbcb1ad7a9bb899a8884af011` |

**A. rész** (`ca9691d`). A `spec_21d_thm9`, a `spec_21d_cor10` és a `spec_21d_thm14` szó szerint a `Challenge5a.lean`-be került. Megoldás, példák, három ellenpróba; a Comparator a `nanoda` kernellel elfogadja. Az `extract-check.py` ellenőrzi, hogy a szöveg a befagyasztott fájléval egyezik.

**B. rész** (`4bdae3e`). A `b19_never_hits` és a `b19_common_law_needed` a `BellRandom.lean` végére került (`Bell` névtér). A könyvtárban így 1508 tétel van.

**C. rész** (`1c2f102`).

- *A nevek.* Mind a tíz név pontosan egyszer szerepel. Közös fogalmat a két fájl nem definiál kétszer.
- *Fordítás.* A `Challenge6.lean` nem fordul le, a `Challenge6b.lean` pedig importálja. Az üzenetek a `fordito-uzenetek-5.md`-ben vannak. Az ok: öt `{state with …}` kifejezés rossz sortörése, és a megszűnt `List.get?`. A második javítható volna az engedélyezett körben, az első nem szerepel benne, és egymagában a második nem elég.
- *Technikai javítás: egy sem.* A beérkezett fájlok változatlanok. `Primcodable`, `Encodable` vagy `Decidable` példány megadására és átnevezésre nem volt szükség.
- *Ami a hibás fájltól független.* A `spec_18c_refutable`, a `spec_18c_limit` és a `spec_21e_computable` szó szerint a `Challenge6a.lean`-be került, a `ComputableRandomizedQuestioningJudge` definícióval. Megoldás, példák, három ellenpróba; a Comparator elfogadja.
- *A másik hét állítás.* Mind igaz, és a definíciók másolatán bizonyítva van (`Solution6.lean`, `Solution6b.lean`), 12 ellenpróbával és példákkal. Az `extract-check.py` ellenőrzi, hogy a másolat a fenti két ponttól eltekintve szó szerinti. Egy tárhelyen kívüli munkapéldányon, ahol csak ez a két pont változott, a Comparator a `nanoda` kernellel mindkét fájl megoldását elfogadta (7 és 8 állítás), és az ürességvizsgálat sem talált semmit. Elfogadottnak ettől még nem számítanak.
- *Hamis vagy üres állítás nincs a tíz között.*
- *A bizonyítások.* A specifikáció egy konkrét regisztergépet rögzít, ezért be kellett bizonyítani, hogy ez a gép univerzális: minden primitív rekurzív függvényre van programja, az értelmezője kiszámítható, és a programszámozása a Mathlibével mindkét irányban fordítható. A Kleene O-k közti fordítás a rekurziós tételt használja. Részletek: `differences.md` 6.9. pont.
- *Egy technikai részlet.* A `RegisterInstruction` automatikus `Encodable` példánya privát segéddefiníciókat használ, és ezek neve tartalmazza a modul nevét. A Comparator név szerint hasonlít össze, ezért a `Bridge6.lean` ezt az egy típust a `Challenge6` modulnév alatt vezeti be. A bizonyítások helyességét ez nem érinti.

**D. rész** (`1395bfc`). A hamis `spec_21d` és a csak általa használt `HasRandomizedNatRefutableWitnessFormat` kikerült a `Challenge4b.lean`-ből: helyette a `Challenge5a.lean` és a megmaradt `spec_21d_fails` áll. A `Refuted4b.lean`, a `Challenge5.lean` és a `Refuted5.lean` a `history` mappába került. A `spec_15_W`, a `spec_15_O` (`2c`), a `spec_18d_O` (`3b`), a `spec_22d` és a `spec_22d_halting` (`4c`) régi, üres változata a helyén maradt, mert az új változatukat a Comparator még nem fogadhatta el.

**A 22 számozott állítás.** 18-at teljesen fednek elfogadott specifikált állítások (eddig 16-ot), kettőt részben (19., 22.), kettőt egyáltalán nem (3., 15.). A táblázat a `differences.md` 6.8. pontjában van.

**Végső számok.** Első rész: 16 elfogadott állítás, 25 ellenpróba. Második rész: 83 elfogadott állítás (73 a kért 81-ből, négy segédállítás és a hat kiemelt), 100 ellenpróba. Várakozó: a `Challenge6.lean` és a `Challenge6b.lean` további 12 tétele (a hét kért állítás és öt segédállítás), 12 ellenpróbával.

**Ellenőrzés.** A `verification/verify.sh` könyvtári része: ALL CHECKS PASSED (1508 tétel, 4911 deklaráció, 63 modul, a `nanoda` 41 869 deklarációt fogadott el). A `spec-check.sh`: SPECIFICATION CHECKS PASSED. A kettő két másolaton, egyszerre futott, a C. és a D. rész állapotán is. A `verify.sh` a modulokat mostantól több szálon játssza újra; az ellenőrzött modulok ugyanazok. A bizonyításokat és az összevetést a Claude Code készítette.

### Harmincadik kör: a `Challenge6.lean` javítása, a `Challenge6.lean` és a `Challenge6b.lean` elfogadása, a régi üres állítások kivezetése

**A feladat.** A szerző pótolta a `visszajelzes-5.md` fájlt, és engedélyezte a `Challenge6.lean` sortöréseinek javítását: „javíthatod a sortöréseket az csak formai”. Ezzel a 27. feladat két nyitva maradt része lezárható.

**Befagyasztás** (`589e753`). A `visszajelzes-5.md` változtatás nélkül a `verification/blind-spec-feedback-5.md` helyre került. SHA-256: `bdf7f010bad6c61a0d65ccb2b5d0e2cc43633d14ac1fc4e37461c86528f8c78f`.

**A javítás** (`b1c8abb`). Csak a `runRegisterMachineFuel` definíció változott, öt sortörés és egy jelölés. A sorszámok a befagyasztott fájléi (`9faade0`).

- 50. sor, az új fájlban 50. sor (megszűnt jelölés; ugyanaz a lista-hozzáférés):

  ```diff
  -       match program.get? state.pc with
  +       match program[state.pc]? with
  ```
- 57–59. sor, az új fájlban 57. sor (sortörés):

  ```diff
  -             {state with pc := target,
  -               registers := updateRegister state.registers register
  -                 (state.registers register + 1)}
  +             {state with pc := target, registers := updateRegister state.registers register (state.registers register + 1)}
  ```
- 65–67. sor, az új fájlban 63. sor (sortörés):

  ```diff
  -               {state with pc := positiveTarget,
  -                 registers := updateRegister state.registers register
  -                   (state.registers register - 1)}
  +               {state with pc := positiveTarget, registers := updateRegister state.registers register (state.registers register - 1)}
  ```
- 71–73. sor, az új fájlban 67. sor (sortörés):

  ```diff
  -             {state with pc := target,
  -               registers := updateRegister state.registers targetRegister
  -                 (if bit then 1 else 0)}
  +             {state with pc := target, registers := updateRegister state.registers targetRegister (if bit then 1 else 0)}
  ```
- 79–80. sor, az új fájlban 73. sor (sortörés):

  ```diff
  -             {state with pc := target,
  -               output := state.output ++ [decide (state.registers register ≠ 0)]}
  +             {state with pc := target, output := state.output ++ [decide (state.registers register ≠ 0)]}
  ```
- 86–87. sor, az új fájlban 79. sor (sortörés):

  ```diff
  -                 {state with pc := target,
  -                   registers := updateRegister state.registers targetRegister value}
  +                 {state with pc := target, registers := updateRegister state.registers targetRegister value}
  ```

Az ok a sortöréseknél: a második mező kevésbé volt behúzva, mint az első, és a Lean az ilyen `{state with …}` kifejezést nem olvassa el. Jel nem változott. Az `extract-check.py` ellenőrzi, hogy a fájl a térközöktől és a `program[state.pc]?` jelöléstől eltekintve a beérkezett; egy szándékosan megváltoztatott példányt elutasított. A `Challenge6b.lean` változatlan. A javított `Challenge6.lean` SHA-256 összege `e124fdbba5673be8bbbe3423c3910e53e71efc7e7009420cd0f88e86bdb4395d`.

**Az elfogadás** (`d4fc157`). Mindkét fájl lefordul. A Comparator a Lean kernelével és a `nanoda` kernellel elfogadja a `Challenge6.lean` 7 és a `Challenge6b.lean` 8 állításának megoldását. Az ürességvizsgálat (28 definíció és 7 állítás, illetve 6 definíció és 8 állítás) nem talált semmit. A 15 ellenpróbát a Comparator elutasítja, és mind bizonyítottan hamis. A bizonyítások a 29. körben készültek; most csak a fejlécük változott. A `Challenge6a.lean` megszűnt: csak azért készült, mert a `Challenge6b.lean` akkor nem fordult le. Három állítása a `Challenge6b.lean`-ben elfogadott, a három ellenpróbája a `negative6b` mappába került.

**A kivezetés** (`47f225b`). Kikerült az öt régi, üres állítás, mert az új változatukat a Comparator elfogadta, és velük a csak általuk használt definíciók:

| Fájl | Állítás | Definíciók |
| --- | --- | --- |
| `Challenge2c.lean` | `spec_15_W`, `spec_15_O` | `PartialComputableIndexing`, `IndexedLe`, `IndexedField`, `IndexedLt`, `IsWellOrderingIndex`, `WellOrderingIndices`, `SetCharacteristic`, `KleeneNotationSystem`, `KleeneO`, `KleeneLt`, `KleeneOCharacteristic` |
| `Challenge3b.lean` | `spec_18d_O` | `OracleProgramEnumeration`, `OracleProgramHalts`, `OracleJump`, `EmptyOracle`, `IsHighOracle` |
| `Challenge4c.lean` | `spec_22d`, `spec_22d_halting` | a fájl egésze a `history` mappába került, az `Empty4c.lean`-nel együtt |

A `Pi11Definable`, a `ComputableManyOneReduces` és a `Pi11Complete` a `Challenge2c.lean`-ben maradt, mert a `Challenge6b.lean` használja. Annak a bizonyítása, hogy a régi szerkezeteknek nincs példánya, a `Refuted2.lean`-ben megmaradt, a definíciók szó szerinti másolatán. A megmaradt állítások szövege nem változott. A `spec-check.sh`-ban nincs többé megoldás nélküli vagy várakozó állítás.

*Megjegyzés a commitokhoz.* A két `4c` fájl áthelyezése tévedésből már az elfogadás commitjába (`d4fc157`) bekerült, a `lakefile.toml` hozzá tartozó módosítása csak a következőbe (`47f225b`). Ezért a `d4fc157` önmagában nem fordul le. Az elfogadás ellenőrzése az áthelyezés előtti munkapéldányon futott; a `47f225b` állapota külön is ellenőrizve van.

**A 22 számozott állítás.** 21-et teljesen fednek elfogadott specifikált állítások (eddig 18-at). A kivétel a 19. tétel: a valószínűségi változatnak azt a mondatát, hogy a közös eloszlás feltétele nem hagyható el, egyik specifikált állítás sem mondja ki. A tárhely bizonyítja (`Bell.b19_common_law_needed`). A táblázat a `differences.md` 6.8. pontjában van.

**Végső számok.** Első rész: 16 elfogadott állítás, 25 ellenpróba. Második rész: 95 elfogadott állítás, 112 ellenpróba. Összesen 111 állítás és 137 ellenpróba. A 81 kért állításból 80 elfogadott, hét közülük az új változatában; a hamis `spec_21d` helyett három állítás áll.

**Ellenőrzés.** A `verification/verify.sh` könyvtári része: ALL CHECKS PASSED (1508 tétel, 4911 deklaráció, 63 modul, a `nanoda` 41 869 deklarációt fogadott el). A `spec-check.sh`: SPECIFICATION CHECKS PASSED, az elfogadás és a kivezetés állapotán is. A könyvtár fájljai ebben a körben nem változtak. A javításokat és az összevetést a Claude Code készítette; a második részt a szerző nem vetette össze a cikkel.

### Harmincegyedik kör: a 22 számozott állítás lefedettsége és a README végleges alakja

**A feladat.** (A) A szerző második ellenőrző lapjának felvétele. (B) A 19. tételhez tartozó, nem fedett mondat besorolása. (C) A README a végleges állapotot írja le, a változatok története ide és a `differences.md`-be való. Lean-fájl nem változott.

**A. Ami hiányzik.** Az `author-check-2.hu.md` nem érkezett meg, ezért nincs a tárhelyen, és a README-k sem hivatkoznak rá. A README-kből kikerült az a mondat, hogy a szerző a második részt nem vetette össze a cikkel; az első lap kilenc állításáról szóló mondat maradt. A teljes összevetésről szóló mondat a lappal együtt kerül be.

**B. A 22 számozott állítás.** A kérdéses mondat („The condition of a common distribution cannot be dropped …”) a `blind-spec-input-2.md` B.19. részében a „Probabilistic version” bekezdésben áll, a 19. tétel (a)–(e) része után, külön címmel. Nem a tétel része, tehát a 30. kör összegzése („21 teljesen fedve, a kivétel a 19. tétel”) túl szigorú volt. A helyes leírás: a specifikáció mind a 22 számozott állítást lefedi, a kísérő szövegnek nem minden mondatát. Ezt a mondatot a tárhely bizonyítja (`Bell.b19_common_law_needed`).

**C. A README-kből kikerült részletek.** A két README rövidebb lett. A következő tények eddig ott is szerepeltek:

- *Átnézések.* Az első három átnézés (nyolcadik kör) a mai alakjában kimondott 14(a) tétel, a 16–21. tétel és a K-ról szóló eredmények előtt készült. Öt számozatlan kijelentés és elavult kommentek hiányát találta, ezeket pótoltuk. A kilencedik körben a dokumentáció bizonyítás nélküli állításait bizonyítottuk vagy átfogalmaztuk. A tizenötödik körben három külön MI-munkamenet nézte át a zajtűrő Bell-tanúsítást, a véletlent használó bírót és a K-ról szóló eredményeket: hamis vagy üres tételt nem talált, de két tétel kevesebbet mondott a kommentjénél (az erősebb alak az `OracleSupplement.lean`-ben van), és a README-ből több feltétel hiányzott (javítva). A tizenhatodik kör egy meg nem jelent kézirattal vetette össze a számozott állításokat: a 3. tétel más programhosszra volt bizonyítva (a szokásosra a `ChaitinOptimal.lean` bizonyítja), nyolc feltétel hiányzott a kéziratból, és aminek nem volt saját tétele, az a `PaperSupplement.lean`-be és a `ChaitinOptimal.lean`-be került.
- *Korai kéziratok.* A 14(b)-hez egy korai kézirat Kreisel bázistételére hivatkozott, χ_TA kiszámíthatatlanságához Tarski tételére. A megjelent változat (B.13., B.14.) ugyanúgy érvel, mint a formalizálás: visszavezetéssel a megállási problémára, illetve közvetlen Σ¹₁-érvvel. A 20. és a 21. tétel két olyan kérdésre felel, amelyet egy korábbi kézirat nyitva hagyott.
- *A specifikáció első része.* Kilenc számozott állításról szól (2., 9., 14., 19(a), 19(b), 21(a), 22(a), 22(b) tétel és 10. következmény), 16 Lean-állításban, 41 definícióval, 25 ellenpróbával. A Claude Code egy `open` sort és egy típusosztály-példányt adott hozzá. A GHZ-eszköz benne csak a saját korábbi kérdéseit látja, a tárhelyen az összeset. Egy korábbi változat azért bukott meg, mert üresek voltak a definíciói; ezt a Gemini 3.1 Pro írta (21. kör).
- *A specifikáció második része.* 95 állítás, 112 ellenpróba. A kért 81 állítás első változatából 73 volt igaz és nem üres, egy hamis (`spec_21d`), hét üres. Három javítás több volt elavult jelölésnél, ezekre a szerző engedélyt adott: egy definíció válaszhalmaza általános lett, a 3. tételről szóló rész első változata kimaradt, és a `Challenge6.lean`-ben öt sortörés kijavult (25–30. kör).
- *Visszajelzések.* A `blind-spec-feedback-2.md` az első visszajelzés a cikk pontosított mondataival; a `3b` a `Challenge2.lean`-ről szól, még egy pontosított mondattal; a `4` a későbbi fájlok előtti, hat szövegrész végleges alakjával; az `5` a `Challenge5.lean`-ről szól. A `fordito-uzenetek*.md` a fordító üzeneteit tartalmazza.

A README-kben a futási idő is javítva van: a teljes ellenőrzés a specifikációval együtt 20 magos gépen körülbelül 10 perc, nem 5. A Lean-kód készítésének időszaka december 31-ig tart.

**Ellenőrzés.** A `verification/verify.sh` könyvtári része: ALL CHECKS PASSED. A `spec-check.sh`: SPECIFICATION CHECKS PASSED (111 állítás, 137 ellenpróba). A módosításokat és a szövegek összevetését a Claude Code készítette.

### Harminckettedik kör: a szerző második ellenőrző lapja

**A feladat.** A 28. feladat A. része, amely a 31. körben a hiányzó fájl miatt nyitva maradt. Lean-fájl nem változott.

**A lap** (`77317a1`). Az `author-check-2.hu.md` változtatás nélkül került a `verification/` mappába. SHA-256: `bb88a819f756aed1008d2c78aac94b392ca9c1b1ff908bc1b3c6cc68d0864514`. Az első lap (`author-check.hu.md`) változatlan.

**Mit rögzít.** A szerző 2026. december 31-én a többi számozott állítást is összevetette a cikkel, a formális állítások rövid, köznyelvi leírása alapján, és minden sort egyezőnek ítélt. A lap A. részének leírása a tárhely tételei alapján készült, a B. részé a kész specifikáció alapján. A két lap sorai együtt mind a 22 számozott állítást lefedik, minden betűzött résszel. A szerző megjegyzése a 4. tételhez: „Feltéve ha biztosan valódi véletlen generálásról van szó.”

**Amit nem rögzít.** A szerző a Lean-kódot nem ellenőrizte, és nem független értékelő. A bizonyításokat továbbra sem ellenőrizte ember, és független szakértői bírálat nem történt.

**A dokumentumok.** A két README és a `differences.md` a kilenc állításról szóló mondat helyett a teljes összevetést írja le.

**Ellenőrzés.** Csak szöveg változott, ezért `git diff --check` futott. A teljes ellenőrzés utoljára a 31. körben futott, ugyanezeken a Lean-fájlokon.

## Eltérések a cikk szövegétől

**Viselkedés H5-ben.** A cikkben y ∈ ℕ^ℕ, a mondatok egy σ₀, σ₁, … felsorolásán indexelve, és a (tₙ, wₙ) pár egy számba van kódolva. Az első körben (`Tarski.lean`) `y : Sentence → Bool × ℕ`, a harmadik körben (`Prop13.lean`) a formulakódokon indexelt `y : ℕ → Bool × ℕ`. A kilencedik körben a cikk saját ábrázolása is formalizálva van (`Reindexing.lean`): y ∈ ℕ^ℕ, y(n) a σₙ mondatra adott pár 2w + t kódja, tetszőleges kiszámítható, ismétlés nélküli, minden mondatot felsoroló σ-ra. Erre az ábrázolásra is bizonyítva van a 13. állítás minden része és a 14(a) tétel (`SentEnum.H5P_eq_singleton`, `prop13_refutableP`, `prop13_excludesP`, `prop13_formatP`, `thm14aP`).

**Mondatok.** A mondat zárt formula (`Sentence` = `Formula` + zártság), a változók de Bruijn-indexesek. A helyettesítés `τ(m)` a 0 indexű változó helyére az `S…S0` számjegyet írja.

**Igazság.** Az igazságot a csupa 0 változókiértékelés mellett definiáljuk. Zárt formulánál ez nem számít, és nem is kellett hozzá külön lemma.

**Kiszámíthatóság.** Kiszámíthatóságon a Mathlib `Computable` fogalmát értjük (parciálisan rekurzív függvények `Primcodable` kódolással). A cikk 2.2. pontjához hasonlóan a Church–Turing-tézis alapján ezt azonosítjuk a Turing-kiszámíthatósággal. Ugyanez a tesztelő módszerre (`M : List Bool → Bool`) is áll, `true` = „igen”.

**1. tétel (a).** A feladatban kért topológiai alak (`thm1a_open`) azt mondja, hogy az elem *végül csupa false*. A cikk „kiszámítható” állítását a `thm1a_computable` adja (D ⊆ K felhasználásával).

**8. lemma, topológiai mag.** Ez ekvivalenciaként van kimondva (topológiai izoláltság ⇔ kezdőszeletes izoláltság). A C zártsága ehhez nem kell, ezért nem is szerepel feltételként. Ez erősebb a kért állításnál.

**8. lemma, kiszámíthatósági rész.**
- A Π⁰₁-osztály `C B = {ω | ∀ n, B(ω↾n)}`, a cikk 2.5. pontjának relációs definíciója szerint. B-ről nem tesszük fel, hogy fa (kezdőszeletekre zárt). Az algoritmus ehelyett a „jó” szavakat vizsgálja: σ-val kezdődnek, és minden kezdőszeletük B-ben van. Ez pontosan a cikkbeli fa csomópontjainak felel meg.
- A Kőnig-lemma helyett a Cantor-tér kompaktságát használjuk (`IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed`). Ez ugyanaz az érv.

**9. tétel, topológiai mag.** A feltétel: nincs izolált pont. Két alakban van meg: topológiai izoláltsággal (`thm9_core`) és a cikk kezdőszeletes fogalmával (`thm9_core'`).

**2. tétel.**
- A cikk bizonyítása a programok felsorolása elleni diagonalizáció. A Lean-bizonyítás a Baire-kategóriatételt használja: a cikk konstrukciója ennek egy közvetlen példánya.
- Általános alakban bizonyítjuk (`thm2_general`): bármely megszámlálható S ⊇ D-re igaz.
- A feladat absztrakt alakja S = D (`thm2_abstract`), a cikk alakja S = K (`thm2`).

**10. következmény, KK_f.** A KK_f hipotézist közvetlenül egy nem kiszámítható χ sorozat képviseli (`{χ}`), az f függvény nem szerepel.

**3. tétel (Chaitin).**
- A bonyolultságot a program *kódszámával* mérjük (`KC x` = a legkisebb `encode c`, amelyre a Mathlib `Nat.Partrec.Code` c programja 0 bemeneten x-et ad). A kilencedik körben a bithosszal mért változat is bizonyítva van (`KCbit x` = a legrövidebb ilyen kód bithossza; `thm3_bits`, `thm3_bits_data`). A cikk önhatároló kódolását (2·log₂ m tag) a bizonyítás nem igényli.
- Az F formális rendszert absztraktan modellezzük: egy kiszámítható felsorolás `F.thm k = some (x, m)`, amely a „KC(x) > m” tételeket listázza. Egyetlen feltétel a helyesség (minden felsorolt állítás igaz). A cikk további feltétele, hogy F tartalmazza az elemi aritmetikát, azt biztosítja, hogy F egyáltalán ki tudja mondani a „KC(x) > m” állításokat; a modell ezt absztrahálja, mert F ezeket közvetlenül (x, m) párokként sorolja fel. A feltétel tehát nem elhagyva, hanem a modellbe építve van. A Gödel-kódolás részletei nincsenek benne. (*Javítás:* a korábbi jelentések azt írták, hogy az „ellentmondás-mentesség” feltétele elhagyható; a cikk ilyet nem is követel meg, a helyesség pedig maga után vonja.)
- Az állítás erősebb a cikkbelinél: F egyetlen m ≥ c_F-re sem bizonyít „KC(x) > m” alakú tételt, nemcsak m = c_F-re.

**4. tétel (a).** A szabályos érmére (p = 1/2) van bizonyítva, ez a cikk állítása. Az érmetörvény a Mathlib `Measure.infinitePi` és `bernoulliMeasure` fogalmaival van megadva.

**5. tétel.**
- A „formulák” egy tetszőleges megszámlálható F típus elemei. A „φ kijelöli a μ törvényt” reláció tetszőleges `designates : F → Measure Cantor → Prop`, egyetlen feltétellel: minden formula legfeljebb egy törvényt jelöl ki. A cikk „a metaelméletben kifejezhető” feltétele ennél nem erősebb.
- A bizonyításhoz kell még, hogy p ↦ (p-érme törvénye) injektív (`coin_injective`), és hogy [0, 1] kontinuum számosságú.
- A cikk ZFC-modellekre vonatkozó megjegyzése (pontonként definiálható modellek, Hamkins–Linetsky–Reitz) nincs formalizálva; lásd az „Ami nincs formalizálva” részt.

**6. tétel.**
- „Kiszámítható törvény” (`ComputableLaw`): van olyan kiszámítható P, amely minden w szóra megadja a [w] cilinder valószínűségét pontos racionális számként (számláló, nevező). Ez erősebb a kiszámítható valós értékeknél, így a létezési állítás is erősebb.
- A teljes variációs távolság a szokásos ½ Σ |μ[w] − ν[w]| (w ∈ {0,1}ⁿ).
- A konstruált μ′ véges keverék: az első n bitet egy racionális súlyú eloszlás szerint rögzíti, utána szabályos érmét dob.
- A cikk n ≥ 1 feltételére nincs szükség.

**12. állítás (H1, H3).**
- A Π₁-mondatok helyett egy absztrakt, primitív rekurzív `R n x` reláció szerepel („x ellenpélda ψₙ-re”), és T = {n | ∀x ¬R(n, x)}. Ez pontosan a Π₁-mondatok szerkezete (∀x Δ₀); az aritmetikai szintaxis nincs benne.
- A `Prop12.lean` általános tételei a 11. lemma első állítását (T nem eldönthető) feltételként veszik át (`hT`). A negyedik körben a `Lemma11.lean` megadja a konkrét R-t, bizonyítja rá a 11. lemmát, és így a `prop12_H3_arith` már feltétel nélküli. Lásd lent, a 11. lemmánál.
- A 11. lemma második állítása (a hamis Π₁-mondatok felsorolhatók) a modellben közvetlenül következik.
- A H3 sor negatív állításai a 10. következményből jönnek (`cor10_singleton`), mivel χ_T nem kiszámítható.

**Gödel-számozás.**
- A termek és formulák kódja bijekció ℕ-re: a konstruktort a kód 4-es, illetve 5-ös maradéka adja, a részek kódjai `Nat.pair`-rel vannak összefűzve.
- A szintaktikai műveletek primitív rekurzivitását egy általános lemma adja: a strukturális rekurzióval megadott függvény primitív rekurzív, ha a lépésfüggvénye az (a Mathlib `Primrec.nat_omega_rec` lemmájára építve).

**13. állítás (harmadik kör).**
- *Kérdések.* A cikk a mondatok σ₀, σ₁, … felsorolását veszi. A `Prop13.lean`-ben az n-edik kérdés az n kódú *formula*. Ha ez nem mondat, H5 a rögzített (false, 0) választ írja elő („nem kérdés”). A mondatokra vonatkozó feltételek szó szerint a `Tarski.lean` H5 feltételei, az n-edik mondat válasza `y n`. A cikk σ-felsorolásos ábrázolására való átvitel bizonyítva van (`Reindexing.lean`, lásd a kilencedik kört).
- *Válaszok.* A (tₙ, wₙ) pár típusa `Bool × ℕ`. A cikk egy számba kódolt párjára (2w + t) való átvitel szintén az `Reindexing.lean`-ben van; a kódolás bijekció (`decP_encP`, `encP_decP`) és primitív rekurzív.
- *Effektív biztos cáfolás* ℕ^ℕ-típusú téren: van olyan kiszámítható M, amely pontosan a H-n kívüli viselkedéseken mond valamikor „nem”-et (`EffSurelyRefutableN`). A cikk ugyanezt mondja a 4.4. pont elején („a módszer akkor mond nem-et, amikor a látott kezdőszelet kilép B-ből”).
- *Minden gépet kizár.* A cikk ezt Tarski tételéből kapja (χ_TA nem kiszámítható). Először a pontos ekvivalencia van bizonyítva: H5 pontosan akkor zár ki minden gépet, ha χ_TA nem kiszámítható (`prop13_excludes_iff`). A nehezebb irány: ha χ_TA kiszámítható, akkor y* is az, mert a legkisebb tanú kereséssel adódik. A negyedik körben χ_TA kiszámíthatatlansága is bizonyítva van (`chiTA_not_computable`), így az állítás feltétel nélkül megvan (`prop13_excludes`).

**Tanúsítási formátum és 14. tétel (a).**
- *Turing-funkcionál.* A Turing-funkcionál kezdőszelet-alakban van megadva. Egy kiszámítható `Φ : List α → ℕ → Option ℕ` függvény `Φ(l, n) = some v` értéke azt jelenti, hogy a gép az `l` szeletet orákulumként használva `v`-t ad ki. Φ^y(n) = v pedig azt, hogy az első L, amelyre Φ(y↾L, n) definiált, `v`-t ad (`Outputs`). Ez a szokásos use-elv szerinti leírás, és itt ez *a definíció*. A Mathlib `RecursiveIn` fogalmával való egyenértékűséget nem bizonyítottuk, és azt sem, hogy minden orákulumos Turing-gép ilyen alakba írható és viszont (lásd az „Ami nincs formalizálva” részt). Φ^y egyértékűsége bizonyítva van (`Outputs.unique`).
- *Aritmetikus függvény.* f aritmetikus, ha van két szabad változós φ formula, amelyre f(n) = m ⇔ φ(n, m) igaz (`ArithmeticFn`).
- A 14(a) bizonyítása a cikké: H = H5, és Φ^y(n) a legkisebb m, amelyre a φ(n̄, m̄) mondat válasza 1.

**Aritmetizálás (negyedik kör).**
- *Kiszámíthatóság modellje.* „Program” itt a Mathlib `Nat.Partrec.Code` programja (parciálisan rekurzív függvények), nem Turing-gép. A „megállás üres bemeneten” a 0 bemeneten való megállás. A Turing-gépekkel való egyenértékűség standard eredmény; a cikk 2.2. pontjához hasonlóan a Church–Turing-tézis alapján azonosítjuk a kettőt, a Lean-ben nem bizonyítjuk. A Mathlib megállási tétele (`ComputablePred.halting_problem`) erre a modellre szól.
- *Reprezentálhatóság.* A primitív rekurzív függvényeket a Mathlib `Nat.Primrec'` (vektoros) definíciója adja. A β-függvény a Mathlib `Nat.beta` függvénye (`Nat.unpair`-rel és maradékkal); a kínai maradéktétel részét a Mathlib bizonyítja. A cikk nem részletezi, melyik β-függvényt használja, ez nem érinti az állításokat.
- *Tarski.* A cikk úgy érvel, hogy az aritmetikai igazság nem definiálható (Tarski), ezért nem kiszámítható. A 13. állításhoz a következtetés eredményét bizonyítjuk közvetlenül: ha χ_TA kiszámítható volna, a megállási probléma is eldönthető lenne. A kilencedik körben maga a definiálhatatlansági tétel is bizonyítva van (`tarski_undefinability`).
- *Megállás formulája.* A megállást a primitív rekurzív „s lépésen belül megáll” függvény (`Code.evaln` alapján) reprezentációjából kapjuk: megáll ⇔ ∃s haltStep(e, s) = 1.

**11. lemma és a Π₁-mondatok.**
- *Π₁-mondat.* ∀x δ(x), ahol δ korlátos (Δ₀) formula, és legfeljebb x szabad benne. A Δ₀ formulák: atomok, ¬, ∧, és a korlátos kvantor ∃y (y < t ∧ φ), ahol a t korlát nem tartalmazza y-t. A korlátos ∀ ezekből ¬∃¬ alakban fejezhető ki. Több ∀-kvantorból álló blokk itt nincs; a `pi1_block` szerint minden ∀x₁ … ∀xₖ δ mondat egyenértékű egy ilyen egykvantoros mondattal (∀x ∀x₁ ≤ x … ∀xₖ ≤ x δ), így ez a forma nem szűkebb a szokásosnál.
- *Felsorolás.* ψₙ = ∀x δₙ(x), ahol δₙ az n kódú formula, ha az Δ₀, és legfeljebb a 0 indexű változó szabad benne; különben δₙ a 0 = 0 formula. A „rossz” indexek így az igaz ∀x (0 = 0) mondatot kapják. A felsorolás minden Π₁-mondatot tartalmaz (`psi_enc`). A kilencedik körben a 11. lemma és a 12. állítás H1–H3 sora *tetszőleges* kiszámítható, minden Π₁-mondatot felsoroló felsorolásra is bizonyítva van (`Enumerations.lean`).
- *Primitív rekurzív ellenőrzés.* Az „x ellenpélda ψₙ-re” reláció primitív rekurzív (`primrec_Rpi`). Ehhez saját Δ₀-kiértékelő kellett (`ev`); a korlátos kvantornál a rekurzió a korlát alatti összes értékre lép tovább.
- *11. lemma, első állítás.* A cikk bizonyítása: „az e-edik gép nem áll meg” e-ből kiszámíthatóan Π₁-mondatként írható fel. Ehhez a megállás Σ₁-alakja kell (∃W D(W, e), D Δ₀). Ezt a reprezentálhatóság Δ₀-változatával kapjuk (`Sigma1.lean`): minden primitív rekurzív F-re z = F(x⃗) ⇔ ∃w δ(w, z, x⃗), ahol δ Δ₀ és w-ben monoton. A monotonitás teszi lehetővé, hogy a kvantorok egyetlen ∃W-be olvadjanak.
- *11. lemma, második állítás.* A „felsorolható” helyett a pontosabb alakot bizonyítjuk: ψₙ hamis ⇔ van x, amelyre a primitív rekurzív R(n, x) igaz (`lemma11b`).

**12. állítás, H2 sor.**
- Az első három oszlop tetszőleges primitív rekurzív R-re bizonyított (a második a 11. lemmát feltételként veszi), a negyedik a konkrét Π₁-felsorolásra. A `prop12_H2_arith` mind a négyet a konkrét felsorolásra mondja ki, feltétel nélkül; a `Pi1Enum.prop12_H2` mind a négyet tetszőleges kiszámítható Π₁-felsorolásra.
- *Határértékben nem igazolható.* A cikk Tot Π⁰₂-teljességére hivatkozik. Ez nincs a Mathlibben, ezért a negyedik oszlopot közvetlen diagonalizációval bizonyítjuk. Minden e programhoz tartozik egy kiszámítható ωₑ viselkedés: a „φₑ(x) nem áll meg” Π₁-mondatok indexein 0, máshol 1. Így ωₑ ∈ H2 ⇔ φₑ totális. Ha M határértékben igazolná H2-t, a rekurziótétel adna olyan e-t, amely minden x-re akkor áll meg, ha M egy x utáni pontban „nem”-et mond ωₑ-n. Ebből ellentmondás adódik. Ez a Tot Π⁰₂-teljességének az a része, amelyet a cikk felhasznál.

**PA és a 12. állítás H4 sora.**
- *A PA axiómái.* A nyelv a cikk 4.4. pontjának nyelve (0, S, +, ·, =, <). Axiómák: Q1–Q6 (a rákövetkező injektív, 0 nem rákövetkező, + és · rekurziós egyenletei), L1–L3 (¬x < 0; x < Sy ↔ x < y ∨ x = y; trichotómia), és az indukció szabályként, paraméterekkel. Ez a PA egy szokásos, < jelet alapjelként tartalmazó változata. A tizedik kör óta bizonyított, hogy pontosan ugyanazokat a mondatokat bizonyítja, mint a tankönyvi Hilbert-stílusú PA, amelyben x < y ↔ ∃z x + Sz = y (`PAEquiv.pa_equivalence`). A 12. állítás bizonyítása ettől függetlenül csak azt használja, hogy a rendszer helyes, a bizonyítások primitív rekurzívan ellenőrizhetők, és a rendszer Σ₁-teljes. A H4 tehát itt az *ezen rendszer szerinti* teljes, ellentmondásmentes bővítések halmaza.
- *Kalkulus.* Egyoldalú (Tait-féle) szekvent-kalkulus, vágással. A szabad változók de Bruijn-indexesek, így a ∀-bevezetésnél nem kell sajátváltozó-feltétel. Az egyenlőség a reflexivitással és egy általános Leibniz-szabállyal (s = t, φ(s) ⊢ φ(t)) van megadva. A levezetés sorok listája, és a premisszáknak korábbi sorokban kell szerepelniük; így a helyesség ellenőrzése egyetlen primitív rekurzív függvény (`valid`).
- *H4 definíciója.* A kérdések indexei formulakódok, mint a 13. állításnál; nem-mondat kódra a válasz 0. Th(ω) = {σ mondat : ω(⌜σ⌝) = 1}, és ω ∈ H4, ha (1) minden σ mondatra σ vagy ¬σ ∈ Th(ω); (2) nincs olyan véges F ⊆ Th(ω), amelyre PA ⊢ ¬⋀F. Ez a cikk bizonyításának (i)–(iii) feltétele. A (ii) feltétel (PA axiómáit állítja) a másik kettőből következik, ezt a `H4_mem_of_prov` bizonyítja. A `H4_closed` szerint Th(ω) deduktívan is zárt, tehát valóban PA teljes, ellentmondásmentes bővítése.
- *Minden gépet kizár.* A cikk Gödel és Rosser tételére hivatkozik. Itt a Rosser-érv közvetlen alakja szerepel. A rekurziótétel ad egy e programot, amely 1-et ad, ha ω állítja a saját ρₑ Rosser-mondatát („e előbb ad 0-t, mint 1-et”), különben 0-t. Ha 1-et ad, akkor PA ⊢ ¬ρₑ, tehát ω ¬ρₑ-t is állítja: ellentmondás. Ha 0-t ad, akkor PA ⊢ ρₑ, tehát ω állítja ρₑ-t: ismét ellentmondás. A Rosser-trükk miatt elég a PA ellentmondás-mentessége (sőt ω-ellentmondás-mentesség sem kell); a PA helyessége csak a nem-ürességhez kell.
- *Π⁰₁.* A módszer három sértést keres a látott kezdőszeleten: nem-mondat kódra 1-es válasz; σ-ra és ¬σ-ra is 0; egy (a szeleten belüli kódú) helyes levezetés, amelynek valamelyik sora állított mondatok tagadásaiból áll. A módszer primitív rekurzív (`primrec_checkH4`), és pontosan a H4-en kívüli viselkedéseken jelez valamikor (`checkH4_iff`).

**4. tétel (b) és (c).**
- *Véletlent használó gép.* Kiszámítható `Φ : List Bool → ℕ → Option ℕ` orákulumos funkcionál, ugyanazzal a use-elvű leírással, mint a 14. tételnél (`Outputs`). Orákuluma a véletlen r ∈ {0,1}^ℕ bitsorozat. A gép r mellett x-et állítja elő, ha minden n-re Φ^r(n) = x(n). A valószínűség a szabályos érme törvénye (`coin half`), mint a 4(a) tételnél. A cikk „véletlent használó gép” fogalmát nem definiálja pontosabban; ez a szokásos modell (de Leeuw és mtsai., Sacks).
- *Értékkészlet.* A (b) részt x : ℕ → ℕ sorozatokra bizonyítjuk; az igen–nem eset (x ∈ {0,1}^ℕ) ennek speciális esete, a válaszokat 0/1-ként kiadva (`thm4c_prob_zero_bool`).
- *Bizonyítás.* A cikk de Leeuw–Moore–Shannon–Shapiro és Sacks tételére hivatkozik. Itt Sacks többségi szavazásos bizonyítása szerepel. (1) Sűrűségi lemma: ha E = {r : Φ^r = x} mértéke pozitív, van olyan [σ] cilinder, amelyben E relatív mértéke 1/2-nél nagyobb. Ezt a mérték külső regularitásából (Mathlib) és a nyílt halmazok azonos hosszú cilinderekre bontásából kapjuk, nem a Lebesgue-féle sűrűségi tételből. (2) x(n) az az egyetlen v, amelyre {r ∈ [σ] : Φ^r(n) = v} mértéke meghaladja [σ] mértékének felét. Ezt a mértéket alulról véges sok szó megszámlálásával közelítjük, így v kereséssel megtalálható. A helyesség a diszjunktságból, a keresés megállása a mérték alulról való folytonosságából következik.
- *(c), második állítás.* A cikk szerint ez a (b) következménye; a Lean-bizonyítás is ez. KK_f-et itt is egyetlen nem kiszámítható sorozat képviseli, mint a 10. következménynél.

**14. tétel (b) és 15. következmény.**
- *Σ¹₁ definíciója.* A Mathlibben nincs másodrendű aritmetika, ezért a paraméter nélküli Σ¹₁ halmazokat Kleene normálalakjukkal definiáljuk: A ⊆ β Σ¹₁, ha van kiszámítható B, amelyre b ∈ A ⇔ ∃z ∈ ℕ^ℕ ∀k B(b, z↾k). Viselkedéshalmazra (hipotézisre) ugyanígy: y ∈ H ⇔ ∃z ∀k B(y↾k, z↾k). Ez definíciós választás. Kleene normálforma-tétele szerint ez ugyanaz, mint a Σ¹₁-formulával való definiálhatóság; ez a tizedik kör óta bizonyított (`Normal.kleene_normal_form`, `Normal.kleene_normal_form_cl`).
- *Hiperaritmetikus.* f hiperaritmetikus, ha a gráfja Δ¹₁. Ez is definíciós választás. A Suslin–Kleene-tétel szerint a Δ¹₁ halmazok pontosan a hiperaritmetikusak. A tizedik körben a hiperaritmetikus hierarchiát (H-halmazok, a Kleene O jelölései szerinti iterált ugrások) is felépítettük, és a tételt bizonyítottuk (`Hyper.suslin_kleene : Hyperarithmetic f ↔ HYP f`). A 14(b) és a 15. következmény tehát a cikk hiperaritmetikus fogalmára is érvényes.
- *14(b) bizonyítása.* A cikk korábbi változata Kreisel bázistételét használta; a jelenlegi változat ugyanazt a közvetlen Σ¹₁-érvet használja, mint a formalizálás (`hyperarithmetic_of_format`), a Suslin–Kleene-tétellel együtt. Az érv: mivel Φ^y = f minden y ∈ H-ra, f(n) = m ⇔ ∃y ∈ H, Φ^y(n) = m, és f(n) ≠ m ⇔ ∃y ∈ H ∃v ≠ m, Φ^y(n) = v. Mindkét oldal Σ¹₁, tehát f gráfja Δ¹₁. A „speciálisan” rész: az eff. biztosan cáfolható H Π⁰₁, az eff. határértékben igazolható H Σ⁰₂, és mindkettő Σ¹₁ normálalakba írható (a tanú a megfelelő lépésszám).
- *W.* A cikk „a φₑ által kiszámított bináris reláció” kifejezését úgy értelmezzük, hogy φₑ totális és 0–1 értékű, a reláció a ≤ b ⇔ φₑ(⟨a, b⟩) = 1, és ez a mezején reflexív lineáris rendezés, amelynek szigorú része jólfundált.
- *W és O nem hiperaritmetikus.* A cikk ezt hivatkozással veszi át (Sacks, 1990). Itt bizonyítva van, sőt erősebben: egyik sem Σ¹₁. Út: univerzális Σ¹₁ halmaz → az átlós halmaz D nem Σ¹₁ → kiszámítható visszavezetés D-ről W-re (a Tₙ fák Kleene–Brouwer-rendezésével) és O-ra (a rekurziótétellel: minden fa-csúcshoz egy 3·5^h jelölést építünk, amely pontosan akkor van O-ban, ha a csúcs alatti részfa jólfundált).
- *Kleene O.* A szokásos definíció: 1 ∈ O; a ∈ O ⇒ 2^a ∈ O; ha φₑ totális, φₑ(n) ∈ O és φₑ(n) <_O φₑ(n+1) minden n-re, akkor 3·5^e ∈ O; <_O a megfelelő élek tranzitív lezártja. A programindexek a Mathlib `Code` kódolása szerintiek (`Denumerable.ofNat Code e`), nem Kleene eredeti indexelése; az O halmaz a választott számozástól függ. A bizonyított állítás (O nem Σ¹₁, sőt Π¹₁-nehéz) erre a számozásra szól; más számozásokra nem mondunk ki semmit.

## Validálás (nyolcadik kör; a tizenhetedik kör végén újrafuttatva)

**Gépi ellenőrzés.** Az `verification/verify.sh` egy paranccsal lefuttatja az alábbiakat (kb. 5 perc):

1. Tiszta újrafordítás (`.lake/build` törlése, majd `lake build`).
2. Darabszámok: 1508 tétel, 1508 `#print axioms` és 1508 kimenet; fájlonként is egyeznek. Csak a `propext`, `Classical.choice`, `Quot.sound` szerepel.
3. Tiltott kulcsszavak: `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `opaque`, `extern`, `ofReduceBool`, `debug.skipKernelTC`. Egyik sincs.
4. Axióma-audit (`AxiomAudit.lean`): egy Lean-metaprogram a lefordított környezet *minden* `Describability.*` deklarációján (4911 db, köztük a definíciók és az automatikusan generált segédtételek) kiszámítja a felhasznált axiómákat. Tiltott axióma nincs.
5. Kernel-újrajátszás (`leanchecker`): mind a 63 modul deklarációit újra átfuttatja a Lean kernelén.
6. Független kernel (`nanoda`, Rustban írt külső típusellenőrző): az összes `Describability.*` deklaráció teljes függőségi lezártját (41 869 deklaráció a core-ból, a Mathlibből és a projektből) exportálja, és csak a három megengedett axiómát engedve újra ellenőrzi. Típusellenőrzési hiba nincs. (A kimenetben szereplő „Unable to print axioms” üzenet a nanoda kiírási lépéséé, nem a típusellenőrzésé; a nyolcadik körben is megjelent.) Negatív próba: ha a `Classical.choice` nincs engedélyezve, az ellenőrzés elbukik, tehát az eszköz valóban ellenőriz.

A `lean4lean` (harmadik független kernel) a toolchainben lévő változatban nem tudja olvasni az .olean fájlokat („incompatible header”), ezért kimaradt.

**Tartalmi átnézés.** (A nyolcadik körben készült; a későbbi körök tételeire nem terjed ki; a 13–15. kör tételeinek átnézését a „Tizenötödik kör”, a cikk szövegével való összevetést a „Tizenhatodik kör” írja le. Nem állítjuk, hogy ember ellenőrizte a bizonyításokat vagy a Lean-állítások hűségét.) A gépi ellenőrzés azt garantálja, hogy a bizonyítások helyesek, azt nem, hogy a Lean-állítások azt mondják, amit a cikk. Ezt három, egymástól és a formalizálás menetétől független átnézés ellenőrizte. Mindegyik a cikk szövegét vetette össze a Lean-állításokkal és az általuk használt definíciókkal (1–3. tétel, 7–10.; 4–6. tétel, 11. lemma, 12. állítás, PA; 13. állítás, 14. tétel, 15. következmény). Szempontok: hű-e az állítás, nem üres vagy triviális-e, és nem maradt-e ki semmi. Eredmény:

- Egyik átnézés sem talált olyan Lean-állítást, amely gyengébb vagy más volna, mint a cikké, vagy amelynek feltételei ellentmondásosak, illetve következménye triviálisan igaz.
- A definíciókat (biztos/határértékes igazolhatóság és cáfolhatóság, K, Π⁰₁, érmetörvény, orákulumos funkcionál, H1–H5, PA, tanúsítási formátum, Σ¹₁, hiperaritmetikus, W, Kleene O) mind a cikkel egyezőnek, illetve dokumentált, standard egyenértékű alaknak találták. A nemürességet mintapéldákkal ellenőrizték (pl. W ≠ ∅, 2 ∈ O, H4 ≠ ∅, a 9. tétel feltételei együtt teljesíthetők).
- Talált hiányok: öt számozatlan kijelentés (pótolva, lásd „Nyolcadik kör”), egy elavult fájlfejléc (`Prop12.lean`, javítva), a 3. tétel feltételeinek pontatlan leírása (javítva), és az átnevezés utáni elavult útvonalak (javítva).
- A PA-ról: az indukciós szabály teljes sémát ad (paraméterekkel), és a helyességet a `prov_sound` formálisan garantálja. Az indukciót a 12. állítás bizonyítása nem használja (a Rosser-érvhez a Σ₁-teljesség és a helyesség elég). Hogy ez „valóban PA”, azt a tizedik kör óta bizonyítás garantálja: a kalkulus a tankönyvi Hilbert-PA-val egyenértékű (`PAEquiv.pa_equivalence`).

## Ami nincs formalizálva

Az alább felsoroltak kivételével a dokumentáció minden matematikai állítása gépileg bizonyított (W és O Π¹₁-teljessége is, `pi11_complete_W`, `pi11_complete_O`); definíciós választásként csak a gépmodell (`Code`, use-elvű funkcionál) szerepel, irodalmi hivatkozásként csak a ZFC-megjegyzés. A Σ¹₁ és a hiperaritmetikus fogalom egyenértékűsége a tankönyvi definícióval (Kleene normálforma-tétele, Suslin–Kleene), valamint a PA-kalkulus egyenértékűsége a tankönyvi PA-val a tizedik körben bizonyítva lett. Ami nincs formalizálva, és miért:

- **Az 5. tétel melletti megjegyzés ZFC-modellekről** (pontonként definiálható modellek, Hamkins–Linetsky–Reitz). A cikk ezt irodalmi hivatkozásként közli, bizonyítás nélkül. Formalizálásához ZFC belső modellelmélete kellene (definiálhatóság egy ZFC-modellben, pontonként definiálható modellek létezése); a Mathlibben erre nincs eszköz, és a feladat szokásos keretein messze túlmutat.
- **Orákulumos Turing-gépek és a use-elvű funkcionál egyenértékűsége**, illetve a `Nat.Partrec.Code` és a Turing-gépek egyenértékűsége. Mindkettő standard modellválasztás; a Mathlib `RecursiveIn` fogalmával való egyenértékűséget nem bizonyítottuk. A cikk 2.2. pontja maga is a Church–Turing-tézisre hivatkozik. (A relativizált ugrás és a H-halmazok is a `Code` programszámozással vannak definiálva.)
- **A relativizált Suslin–Kleene-tétel** (tizenharmadik kör). Az „x-ben hiperaritmetikus” a Δ¹₁(x) alakban szerepel. A hierarchia x fölé építése a tizedik kör öt fájljának relativizálását kívánná; a 14. tétel relatív alakjához nem kell.
- **Kvantummechanikai tények** (tizenharmadik kör). Hogy a GHZ-játékot kvantumeszközök minden fordulóban megnyerik, a CHSH-t nem, irodalmi hivatkozás.
- **A CHSH kvantumos értéke** (tizennegyedik kör). Hogy kvantumeszközök elérik a cos²(π/8) ≈ 0,854 arányt, és többet nem, irodalmi hivatkozás. (A zajtűrő tanúsítás, amely itt korábban hiányként szerepelt, a tizennegyedik körben elkészült.)
- **A sztochasztikusság viszonya Church (1940) fogalmához**, valamint az **emlékező válaszadó véletlent használó bíróval szemben** (tizennegyedik kör). Egyikre sincs szükség a kért állításokhoz.

Elakadás egyik bizonyításnál sem volt, és egyik állítás sincs gyengítve a kért alakhoz képest. A korábbi két átvett feltétel (a 11. lemma a 12. állítás H3 sorában, és χ_TA kiszámíthatatlansága a 13. állításban) a negyedik körben bizonyítva lett. Az ötödik körben a 12. állítás H2 és H4 sora sem akadt el; az egyetlen módszertani eltérés, hogy H2 negyedik oszlopa és H4 első oszlopa a hivatkozott tételek (Tot Π⁰₂-teljessége, Gödel–Rosser) helyett az állításhoz szükséges részük közvetlen bizonyításával készült. A hatodik körben a 4. tétel (b) része sem akadt el; a hivatkozott tétel helyett Sacks bizonyítása van formalizálva. A hetedik körben a 14(b) és a 15. következmény sem akadt el; a cikk által hivatkozott tételek (Kreisel bázistétele, W és O nem-hiperaritmetikussága) helyett közvetlen érvek szerepelnek. A feltételes alakok (`prop12_H3`, `prop13_excludes_iff`) megmaradtak, mert általánosabbak; a feltétel nélküli alakok `prop12_H3_arith` és `prop13_excludes`. A kilencedik körben sem akadt el bizonyítás. A kilencedik kör végén a nagyobb tételek (Kleene normálforma-tétele, Suslin–Kleene, a PA-kalkulusok egyenértékűsége) nem elakadás miatt hiányoztak, hanem terjedelmük miatt külön döntést igényeltek; a tizedik körben elkészültek. A ZFC-megjegyzés a Mathlib jelenlegi eszközeivel nem formalizálható. A tizedik körben (Kleene normálforma, Suslin–Kleene, PA-ekvivalencia) sem akadt el bizonyítás, és egyik állítás sincs gyengítve: a Suslin–Kleene-tétel a teljes, kétirányú `Hyperarithmetic f ↔ HYP f` alakban, a PA-ekvivalencia minden mondatra (és szekventre) bizonyított. A tizenkettedik körben (a 14(b) megfordítása) sem akadt el bizonyítás, és az állítás a kért alakban szerepel; a megadott tervtől eltérő, rövidebb utat lásd a „Tizenkettedik kör” résznél.

## Észrevételek a cikk szövegéhez

Az első tizenhat pont pontosítás. A 17–24. pont a tizenhatodik kör eredménye: ezeknél a cikk 1.0-s változatának mondata a hiányzó feltétel nélkül egy elfajuló esetben nem igaz. A 25–28. pont kiegészítés.

1. **2.5. pont és 8. lemma.** A 2.5. pont a Π⁰₁-osztályt relációval (R(ω↾n)) definiálja, a 8. lemma bizonyítása viszont fát használ („Legyen C a B kiszámítható fa ágainak halmaza”). Ez a 2.5. pont „pontosan a kiszámítható fák ágainak halmazai” mondata miatt rendben van. A Kőnig-lépés („mindegyik feletti részfa véges”) azonban csak akkor helyes, ha B valóban kezdőszeletekre zárt. Egy félmondat erről segítené az olvasót.
2. **8. lemma, topológiai rész.** Az izolált pont kezdőszeletes jellemzéséhez a C zártsága nem kell; az csak a 9. tétel tökéletes-halmaz lépéséhez szükséges.
3. **13. állítás bizonyítása (első kör).** Az indukció („minden τ(m) kevesebb logikai jelet tartalmaz”) azon múlik, hogy a számjegy behelyettesítése nem változtatja meg a logikai jelek számát. Ez a Lean-ben külön lemma (`Formula.size_inst`), a cikkben hallgatólagos.
4. **3. tétel.** A bizonyításhoz csak az kell, hogy F helyes, és „KC(x) > m” alakú tételei kiszámíthatóan felsorolhatók. Az „elemi aritmetikát tartalmazza” feltétel csak ahhoz kell, hogy F ki tudja mondani ezeket az állításokat; ezt egy félmondat tisztázhatná.
5. **12. állítás, H3.** A cikk nₛ-módszerénél érdemes kimondani, hogy ω = χ_T esetén nₛ végtelen sokszor változik. Ennek oka: a mindenkori legkisebb rossznak látszó index egy idő után jónak látszik. Ebből következik, hogy a módszer nem áll be véglegesen „igen”-re. A Lean-bizonyítás pontosan ezt használja (`not_refH3_chiT`).
6. **13. állítás, „H5 minden gépet kizár”.** Ez az állítás nemcsak következik χ_TA kiszámíthatatlanságából, hanem egyenértékű is vele, mert χ_TA-ból a legkisebb tanúk kereséssel kiszámíthatók (`prop13_excludes_iff`). Egy mondat erről megmutatná, hogy a tanúk nem adnak „többlet-kiszámíthatatlanságot” az igazságértékekhez képest.
7. **13. állítás, a módszer.** A 4. feltétel t = 1 esetében a „τ(wₙ) válasza 1” példány koordinátája wₙ-től függ. A módszer ezt csak akkor ellenőrizheti, ha τ(wₙ) indexe már a szeleten belül van. A cikk mondata („minden koordinátája a szeleten belül van”) ezt fedi, de érdemes kimondani, hogy a példányok halmaza is a látott válaszoktól függ.
8. **13. állítás, a Tarski-lépés.** A „Tarski tétele szerint az aritmetikai igazság nem definiálható, ezért χ_TA nem kiszámítható” következtetés kimondatlanul használja, hogy minden kiszámítható halmaz definiálható az aritmetika nyelvén (reprezentálhatóság). A formalizálásban ez a lépés tette ki a munka nagyobb részét. Egy félmondat erről segítené az olvasót, vagy a hivatkozás közvetlenül a megállási problémára is mehetne, ahogy a 11. lemma bizonyítása teszi.
9. **11. lemma bizonyítása.** Az „e-edik gép nem áll meg” Π₁-mondatként való felírásához a megállás *korlátos* formulával kifejezett Σ₁-alakja kell, nem csak a megállás definiálhatósága. Ez a standard Σ₁-reprezentálhatóság, de a lemma bizonyításának lényegi része.
10. **12. állítás, H4, (ii) feltétel.** A bizonyításban a (ii) feltétel („PA minden axiómáját állítja”) a másik kettőből következik, ha a (iii) feltételt „PA-ban nem vezethető le ellentmondás véges sok állított mondatból” alakban értjük. Ha ugyanis A axióma, és ω nem állítja, akkor (i) miatt ¬A-t állítja, és PA ⊢ ¬¬A. A (ii) elhagyható, vagy jelezni lehetne, hogy csak a szemléletesség kedvéért szerepel.
11. **12. állítás, H4, „Gödel–Rosser”.** A „nincs kiszámítható eleme” lépéshez valóban Rosser formája kell (vagy PA lényeges eldönthetetlensége): Gödel eredeti tétele ω-ellentmondás-mentességet tesz fel, az pedig H4 elemeire nem teljesül feltétlenül. Ezt egy félmondat tisztázhatná.
12. **12. állítás, H2, negyedik oszlop.** A Tot Π⁰₂-teljességére való hivatkozás helyettesíthető egy rövid, közvetlen diagonalizációval (rekurziótétel), ahogy a formalizálás teszi. Ez önállóbbá tenné a bizonyítást.
13. **4. tétel (b).** A bizonyítás csak azt használja ki a szabályos érméről, hogy a cilinderek valószínűsége kiszámítható (2^−|σ|). A tétel így minden kiszámítható törvényű véletlenforrásra érvényes; ezt egy félmondat jelezhetné, mert a 6. tétel éppen kiszámítható törvényekről szól. (A formalizálás a cikk állítását, a szabályos érmét fedi le.) A tétel megfordítva is igaz (`thm4b_converse`): x pontosan akkor kiszámítható, ha egy véletlent használó gép pozitív valószínűséggel előállítja.
14. **14. tétel (b).** A cikk korábbi változata Kreisel bázistételét használta; a jelenlegi változat ugyanazt a közvetlen Σ¹₁-érvet használja, mint a formalizálás (`hyperarithmetic_of_format`), a Suslin–Kleene-tétellel együtt. Mivel a formátumban Φ^y = f minden y ∈ H-ra, f gráfja és a komplementere is közvetlenül Σ¹₁; ez megmutatja, hogy csak a H-n való egyértelműség számít.
15. **14. tétel (a) és (b) összhangja.** A két rész együtt azt adja, hogy minden aritmetikai függvény hiperaritmetikus (`hyperarithmetic_of_arithmetic`); a formalizálás ezt mint ellenőrzést bizonyítja. A cikk korábbi változatában említett „nyitott rés” tehát pontosan a hiperaritmetikus, de nem aritmetikai függvényekre vonatkozik. Effektíven biztosan cáfolható formátumokra ez a rés nem nyitott: minden hiperaritmetikus függvénynek van ilyen formátuma, így a tanúsítható képességek pontosan a hiperaritmetikusak. Ez ismert eredmény (Monin & Patey 2019; Kihara, Marcone & Pauly 2020, Corollary 3.3), a cikk jelenlegi változata a 14. tételben a teljes jellemzést közli; a tizenkettedik körben gépileg ellenőrizve (`thm14_converse`, `thm14_iff`).
16. **15. következmény.** A következmény erősebb alakban is igaz: W és O nem is Σ¹₁, sőt Π¹₁-teljes (`pi11_complete_W`, `pi11_complete_O`), így a 14(b) első mondata (Σ¹₁ hipotézis) közvetlenül alkalmazható. A cikk „mert O sem hiperaritmetikus” indoklása helyes; a Lean-bizonyítás a W-re és O-ra egyaránt az átlós halmazból való visszavezetést használja.
17. **19(c) tétel.** Hiányzik egy feltétel. Ha egy kérdést egyik táblázat sem nyer meg, és a bemenet mindig ezt kérdezi, akkor sem lokális, sem az egész kérdést látó modell nem nyer (`local_wins_fails`). Javaslat: „If every question is won by at least one table, then for every input …”. Ez pontosan a szükséges feltétel (`local_wins_iff`).
18. **19(d) tétel.** Legalább két kérdés kell. Egyetlen kérdésnél az egyetlen bemenet kitalálhatatlan (minden tipp helyes) és kiszámítható is (`unguessable_one_question`). Javaslat: „If there are at least two questions, …”.
19. **20(e) tétel és a 3. táblázat első három sora.** A tagadó részekhez kell, hogy egy forduló megnyerhető és el is veszíthető legyen; különben az arány állandó. Javaslat: „provided a round can be both won and lost”.
20. **4.7. pont, modell.** Mondjuk ki: „The questions and the possible answers are finite in number.” Végtelen sok táblázatra a 19(a) elromolhat: ha az s táblázat csak az f(s) kérdésen veszít, és f nem kiszámítható, akkor az „n-edik fordulóban az n-edik táblázat” modell kiszámítható, és nyerhet kitalálhatatlan bemeneten.
21. **1. táblázat, 4(c) tétel, 10. következmény.** KK_f-nél f: ℕ → {0, 1} kell. Ha f más értéket is felvesz, KK_f üres, tehát triviálisan igazolható.
22. **2.2. pont.** A mondatok felsorolása legyen „computable enumeration without repetition”. Ismétlődő felsorolásnál H4 nem cáfolható biztosan, mert véges szelet nem mutatja meg, hogy egy mondatot és a tagadását sem állítja. H1–H3-hoz ez nem kell.
23. **18(c) állítás, utolsó mondat.** „Theorem 9 also holds relative to x, for hypotheses that contain no sequence computable from x.” A „minden gépet kizár” feltétel kevés: ha x egy nem kiszámítható 0–1 sorozat, akkor {x} relatívan cáfolható és egyelemű.
24. **21. tétel, modell.** Az (e) részhez az is kell, hogy az egyes kérdések választása esemény legyen: „each single question and each single verdict is an event”.
25. **2.6. pont, a „négy eltérés”.** A lista nem teljes. Hiányzik belőle: a Π₁-mondatok alakja (egy kvantor és korlátos mag; `pi1_block`), a formulakódokkal való indexelés H4-nél és H5-nél (az átvitel: `Reindexing.lean`), a saját PA-kalkulus (`pa_equivalence`), W függése a programszámozástól, és hogy F a „KC(x) > m” alakú tételeinek felsorolása. A programhossz már nem eltérés, ha az A1 táblázat a `Chaitin.thm3_optimal` tételre hivatkozik. Javaslat: „mainly in the following respects”.
26. **A1 táblázat.** Érdemes hozzávenni a fenti 19 új tétel közül a táblázatban említetteket, továbbá: `cor10_singleton`, `Pi1Enum.prop12_H1`–`H3`, `SentEnum.prop12_H4P`, `SentEnum.H5P_eq_singleton`, `H3_eq_inter`, `unbounded_counterexample`, `certFormat_excludes`, `Normal.kleene_normal_form_cl`, `oracle_goes_beyond_chiO`, `baire_gap_nat`, `wins_not_surelyVerifiable`, `wins_effLimitVerifiable`. A `lemma11a` és a `lemma11b` két névtérben is létezik; a cikk a `Describability.lemma11a`-ra gondol.
27. **17(b) bizonyításvázlata.** „The conversation can be recovered computably” csak kiszámítható q-ra igaz, a tétel viszont tetszőleges q-ról szól. A „computably” szó elhagyható, mert a 2. tétel tetszőleges módszerre szól.
28. **21(c) tétel és az 5.8. pont.** A „no precursor” mondathoz hozzátartozik, hogy a megszámlálható metszet osztálya (Π⁰₃) ugyanaz, mint Kelly fokozatos igazolásáé (1996, 4.22. és 7.9(c) állítás), és hogy K ∈ Σ⁰₃ ∖ Π⁰₃ Kellynél a 7.12. állítás. Az érmét dobó bíróra ettől még nem találtunk előzményt. Pitt (1989) idézett oldalait a tizenötödik körben olvastuk, így a „we have seen only the abstract” mondat frissíthető.
17. **Az eredmények eredete.** A formalizált állítások irodalmi megfelelői:

| A cikk állítása | Lean-tétel | Eredet |
| --- | --- | --- |
| 10. következmény, egyelemű eset | `CantorSpace.cor10`, `CantorSpace.cor10_singleton` | Kelly & Schulte (1995), Lemma 7.B.4 |
| 13. állítás (igazság + legkisebb tanúk, Π⁰₁-szingleton) | `prop13_singleton`, `prop13_refutable`, `prop13_excludes` | Kelly & Schulte (1995), Lemma 7.C.5–7.C.6; a szerzők Hilbert és Bernays klasszikus eredményére vezetik vissza (30. o.), és a bizonyításban Hinman (1978, 4.3. tétel) kifejtését követik; itt az aritmetika mondataira és a Tarski-féle igazságfeltételekre fogalmazva |
| 14(b), egyelemű aritmetikus eset | `thm14b` | Kelly & Schulte (1995), Lemma 9.2 |
| 14. tétel, teljes jellemzés | `thm14_converse`, `thm14_iff` | ismert: Monin & Patey (2019); Kihara, Marcone & Pauly (2020), Corollary 3.3 (Π⁰₁-szingleton eleme hiperaritmetikus) |
| 4.2. megjegyzés (korlátlan válaszok) | `unbounded_counterexample` | összhangban Kelly & Schulte (1995), Theorem 5.1 (végtelen megfigyelési ábécé) |
| 9. tétel | `CantorSpace.thm9_limit`, `thm9_refutable` | Kreisel (1959) megfigyelésének következménye (megszámlálható Π⁰₁-osztálynak van kiszámítható eleme; Cenzer 1999); a nem egyelemű mechanizmus-hipotézisekre való alkalmazás a cikké |
| 1–6. tétel | lásd a cikk A. függelékét | ismert eredmények alkalmazásai vagy elemiek |
| 5.3., interaktív megfigyelés | `intSurelyVerifiable_iff` … `int_thm14_iff`, `memory_surely_iff` … `memory_thm14_iff`, `rewind_thm2` | gépileg bizonyított; nem találtunk előzményt, nem tudjuk, új-e; a kérdésfelvetés Turing (1950), Block (1981), Kelly (1996) és Angluin (1988) nyomán |
| 5.3., topologikus = orákulumra relatíve effektív | `surely_iff_exists_oracle`, `limit_iff_exists_oracle` | ismert: Moschovakis (2009), 3E.4. tétel |
| 5.3., egyetlen viselkedés orákulumigénye | `singleton_refutable_iff`, `singleton_limit_iff`, `baire_singleton`, `baire_gap` | ismert: az izolált elemről szóló eredmény relativizálva (Cenzer 1999); Moschovakis (2009), 3E.16, 4A.8 |
| 5.3., 14. tétel orákulumra relatíve | `thm14_rel_iff` | ismert: Moschovakis (2009), 4A.8 és 3I.2; Kihara, Marcone & Pauly (2020), Corollary 3.4 |
| 5.3., Bell-típusú tanúsítás | `certifies_nonmachine`, `chsh_certifies`, `ghz_certifies`, `certifies_ae` | gépileg bizonyított; rokon Bendersky és mtsai (2016, 2017) eredményeivel, más feltevések mellett |
| 5.3., a bemenetre tett feltevés pontos alakja | `localMachine_iff`, `chsh_iff`, `ghz_iff` | gépileg bizonyított; az egyik irány Bendersky és mtsai (2016) kiszámíthatósági kiskapuja; az egyenértékűségre nem találtunk előzményt, nem tudjuk, új-e |
| 4.5./5.8., véletlent használó bíró | `cutpoint_limitVerifiable`, `cutpoint_eff`, `twoSided_iff`, `effTwoSided_iff`, `twoSided_notK_iff` | gépileg bizonyított; véges automatákra a topologikus rész Chadha, Sistla & Viswanathan (2011) 3.2. lemmája; rokon Pitt (1989); az általános és az effektív alakra nem találtunk előzményt, nem tudjuk, új-e |
| 4.5./5.8., igazolás 1 valószínűséggel | `almostSure_iff`, `effAlmostSure_iff`, `almostSure_notK` | gépileg bizonyított; a Π⁰₃ osztály és K ∈ Σ⁰₃ megvan Kellynél (1996, 4.22., 7.9(c), 7.12. állítás); az érmét dobó bíróra nem találtunk előzményt, nem tudjuk, új-e |
| K, fokozatos igazolás, {χ_TA}, magas orákulumok | `MachineSide.lean`, `Gradual.lean`, `Lucas.lean`, `HighOracle.lean` | lásd a „Tizenötödik kör” táblázatát |
| 4.7./5.8., statisztikai Bell-tanúsítás | `certify_stat`, `certifies_stat_ae` | gépileg bizonyított; rokon Bendersky és mtsai (2016); az egyetlen rögzített modellre vonatkozó becslés (`fixed_model_tail`) ismert típusú (Gill 2003; Bierhorst 2014) |
| 4.7./5.8., a bemenetre tett feltevés pontos alakja, statisztikai | `chsh_stat_iff`, `ghz_stat_iff`, `stat_iff_only_uniform` | gépileg bizonyított; nem találtunk előzményt, nem tudjuk, új-e |

A matematikai eredmények túlnyomó része ismert, vagy ismert eredmények változata. A cikk saját hozzájárulása (tudomásunk szerint): a H1–H4 mechanizmus-hipotézisek besorolása (12. állítás), a 9. tétel alkalmazása nem egyelemű hipotézisekre, a tanúsítási formátum fogalma, valamint két értelmező következtetés: a tesztelhetőségi dilemma és az, hogy a reflexió eredménye tanúsítható, a forrása (Kleene O felismerése) nem. Ez a tárhely az összes számozott állítás gépi ellenőrzése, nem új matematikai tételek gyűjteménye. A teljes hivatkozások a README végén vannak.

18. **Bibliográfiai pontosítás.** Bendersky és mtsai 2017-es cikkének cikkszáma *Physical Review Letters* 118, **130401** (DOI: 10.1103/PhysRevLett.118.130401), nem 130201.
19. **5.3. szakasz.** A három irány eredményét és a javasolt megfogalmazásokat a „Tizenharmadik kör” rész egyes irányainak „Mit változtat a cikkben” bekezdése tartalmazza.
20. **4.5., 4.7., 5.1., 5.8. pont és konklúzió.** Az 5.8. pont két nyitott kérdésére a „Tizennegyedik kör” rész ad választ, a javasolt módosításokkal. Az 5.8. pontban ez a két kérdés így már nem nyitott; ami helyettük nyitva marad, ugyanott szerepel.
