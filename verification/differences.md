# Eltérések: specifikáció, tárhely, cikk

A tárgy a specifikáció 4. változata (`Challenge.lean`, SHA-256
`7f47ca36f8c6fa00fcbc7240b5944d23012eb4cbbe5700a2cd0199c6c23b1187`). Ez a GPT-6 által írt 2. változat, a Claude Code két
technikai kiegészítésével. „Tárhely”: a `Describability` könyvtár. A cikk mondatai a `blind-spec-input.md` szövegéből valók.

**Eredmény.** A specifikáció mind a 16 állítása igaz, és a `Solution.lean` a hidakon át, a tárhely tételeiből vezeti le
őket. Hamis állítás nincs. A tárhely állításai közül egy sem tér el a cikktől úgy, hogy a specifikáció ezt kimutatta volna
(4. osztály: nincs). Két helyen a két modell nem azonos: a GHZ-eszközök és a véletlent használó bíró kérdései. Ezeket a
3. szakasz írja le.

**Amit ez nem mutat meg.** Azt, hogy a specifikáció ugyanazt mondja-e, mint a cikk, gép nem ellenőrzi. Az alábbi táblázatot
a Claude Code írta, amely a tárhely bizonyításait is. A szerző 2026. december 30-án tételenként összevetette a cikket a
specifikáció köznyelvi leírásával, és mind a kilenc állítást egyezőnek ítélte (`verification/author-check.hu.md`). A
Lean-kódot nem ellenőrizte, és nem független értékelő.

## 1. A definíciók és a hidak

Minden híd a `Bridge.lean` tétele, a `Bridge` névtérben. „Azonos”: a két definíció kibontva szó szerint ugyanaz.

| A specifikáció neve | A tárhelyen | Híd | Eltérés |
| --- | --- | --- | --- |
| `Behaviour`, `NatBehaviour` | `Cantor`, `ℕ → ℕ` | `spec_behaviour_eq` | azonos |
| `boolPrefix`, `natPrefix` | `pref`, `prefN` | `spec_boolPrefix_eq`, `boolPrefix_eq_prefN`, `spec_natPrefix_eq` | más felírás, ugyanaz a lista |
| `Method`, `NatMethod` | `List Bool → Bool`, `List ℕ → Bool` | nem kell | azonos típus |
| `EventuallySaysYes`, `VerifiesInLimit` | a `LimitVerifiable` belső feltétele | `spec_eventuallySaysYes_iff`, `spec_verifiesInLimit_iff`, `spec_verifiableInLimit_iff` | nincs |
| `VerifiesWithCertainty` | a `SurelyVerifiable` belső feltétele | `spec_verifiesWithCertainty_iff`, `spec_verifiableWithCertainty_iff` | nincs |
| `EffectivelyVerifiableInLimit` | `EffLimitVerifiable` | `spec_effectivelyVerifiableInLimit_iff` | nincs |
| `EffectivelyRefutableWithCertainty` | `EffSurelyRefutable` | `spec_effectivelyRefutableWithCertainty_iff` | nincs |
| `K` | `K` | `spec_K_eq` | azonos |
| `KK` | `{f}` | `spec_KK_eq` | a tárhely egyelemű halmazt ír |
| `TuringFunctional`, `IsWitnessFormat` | `CertFormat` | `spec_outputs_iff`, `spec_isWitnessFormat_iff`, `spec_exists_witnessFormat_iff` | a specifikáció megköveteli, hogy a kimenet hosszabb szeletnél megmaradjon; a tárhely az első kimenetet veszi. Adott H-hoz pontosan akkor van egyik, ha van másik |
| `EffectivelyRefutableNatWithCertainty` | `EffSurelyRefutableN` | `spec_effectivelyRefutableNat_iff` | nincs |
| `Sigma11Definable`, `Delta11Definable`, `Hyperarithmetical` | `Sigma11`, `Delta11`, `Hyperarithmetic` | `spec_sigma11_iff`, `spec_delta11_iff`, `spec_hyperarithmetical_iff` | nincs |
| `HasEffectivelyRefutableWitnessFormat` | a 14. tétel jobb oldala | `spec_hasFormat_iff` | nincs |
| `QuestionProfile`, `AnswerTable`, `Game`, `LocalModel` | `Bell.Game S Q`, `List Q → S` | `toGame`, `table₂`, `table₃`, `exists_machine_table_iff` | a tárhelyen S tetszőleges véges típus, az eszközök száma nem szerepel; a specifikációban S az eszközök válaszfüggvényeinek táblázata |
| `questionHistory`, `Unguessable`, `WinsEveryRound` | `prefN`, `Bell.Unguessable`, `WinsAll` | `spec_questionHistory_eq`, `spec_unguessable_iff`, `spec_winsEveryRound_iff` | nincs |
| `boolXor`, `chshGame`, `ghzGame` | `xor`, `chsh`, `ghz` | `spec_boolXor_eq`, `spec_chshGame_eq`, `spec_ghzGame_eq` | a táblázat kódolása más |
| `chshQuestionProfile`, `ghzQuestionProfile` | nincs külön neve | `spec_chshQuestionProfile_eq`, `spec_ghzQuestionProfile_eq` | a `chshQuestionProfile` egyik állításban sem szerepel |
| `GHZDevice`, `GHZDevices`, `ghzDeviceHistory`, `GHZDevicesWinEveryRound` | a `ghz_certifies` feltétele | `spec_ghzDeviceHistory_eq`, `spec_ghzDevicesWin_iff`, `computable_ghzDevice` | **a modell nem azonos**, lásd 3.1 |
| `RandomizedMethod`, `SettledYesEvent`, `ProbabilityOfYes` | `MeasurableJudge`, `Settles`, `(coin half).real` | `toJudge`, `spec_verdictEvent_iff`, `spec_settledYesEvent_eq`, `spec_probabilityOfYes_eq` | **a `question` mezőnek nincs párja**, lásd 3.2 |
| `IsFairCoinMeasure` | `coin half` | `spec_isFairCoinMeasure_iff` | a specifikáció feltételt ad, a tárhely konkrét mértéket; a feltételt pontosan ez az egy mérték teljesíti |
| `ComputableRandomizedMethod` | `EffJudge` és a kérdés egyenletes kiszámíthatósága | `spec_unifComputable_iff`, `spec_computableRandomizedMethod_iff` | mint a Turing-funkcionálnál; a kérdésre vonatkozó rész többlet |

**Híd nélkül maradt** a `question` és a `question_event` mező: a tárhely e tételében nincs megfelelőjük, és az állítások nem
használják őket. A technikai kiegészítésként adott `Primcodable`-példány megválasztása nem számít:
`computable_instance_independent`, `localModel_instance_independent`.

## 2. Az állítások

Osztályok: 1 = a specifikáció írója félreértette a cikket; 2 = a cikk mondata többféleképpen olvasható; 3 = a cikk mondata
pontatlan; 4 = a tárhely állítása tér el a cikktől; „–” = nincs tartalmi eltérés.

| Állítás | Specifikáció | Tárhely | A cikk mondata | Osztály |
| --- | --- | --- | --- | --- |
| 2. | `spec_2`: semmilyen módszer | `CantorSpace.thm2`: ugyanaz | „The property ¬K cannot be verified even in the limit, neither by a computable nor by a non-computable method.” | – |
| 9. | `spec_9`: legalább kontinuum; a két feltétel „vagy”-gyal | `thm9_limit`, `thm9_refutable`: egyenlőség, két tételben | „Then H contains continuum many behaviours. The same holds if H is effectively refutable with certainty.” | –; a tárhely erősebb alakú, de a felső korlát magától teljesül |
| 10., első mondat | `spec_10` | `cor10`: ugyanaz | „… effectively it is neither verifiable in the limit nor refutable with certainty.” | – |
| 10., második mondat | `spec_10_KK` | `cor10_singleton`: a biztos cáfolhatóságot is kizárja | „for every non-computable f the property KK_f is not effectively verifiable even in the limit” | – |
| 14., következmény | `spec_14` | `thm14_iff`: ugyanaz | „f has a witness format in which H is effectively refutable with certainty exactly if f is hyperarithmetical” | – |
| 19(a), első mondat | `spec_19a`: két vagy három eszköz | `Bell.certifies_nonmachine`: az eszközök száma nem számít | „If the input z is unguessable and a local model wins every round on z, then the model is not computable.” | – |
| A.7, CHSH és GHZ | `chsh_game_conditions`, `ghz_game_conditions` | `chsh_noPerfect`, `chsh_critical`, `ghz_noPerfect`, `ghz_critical` | „In both games every table loses on at least one question.” és „(this holds for the CHSH and the GHZ game)” | – |
| 19(a), második mondat | `spec_19a_GHZ`: minden eszköz csak a **saját** korábbi kérdéseit látja | `Bell.ghz_certifies`: minden eszköz az **összes** korábbi kérdést látja | „In the GHZ game this is also true of three separate devices: they cannot all be machines.” | 2 |
| 19(b) | `spec_19b`, `spec_19b_CHSH`, `spec_19b_GHZ` | `localMachine_iff`, `chsh_iff`, `ghz_iff` | „a computable local model that wins every round on z exists exactly if z is not unguessable” | – |
| A.6, következmény | `settledYesEvent_measurable` | `measurableSet_settles`: ugyanaz | „We assume that each of its questions and verdicts is an event, that is, has a probability” | – |
| 21(a) | `spec_21a`: a kérdések is események; a, b tetszőleges valós szám | `cutpoint_limitVerifiable`, `cutpoint_eff`: csak a verdiktek; a küszöb racionális, 0 és 1 közötti is elég | „If there are a < b such that P_ω ≥ b for every ω ∈ H and P_ω ≤ a for every ω ∉ H, then H is verifiable in the limit without randomness as well. If the judge is computable, then effectively so.” | 2 |
| 22(a) | `spec_22a`: a módszer nem kiszámítható | `K_limitVerifiable`; a „nem kiszámítható” a 22(b)-ből következik | „K is verifiable in the limit by some non-computable method.” | – |
| 22(b) | `spec_22b` | `K_not_effLimitVerifiable`, `exists_cone`: ugyanaz | „… there is a finite initial segment such that it says “yes” to all its continuations.” | – |

## 3. Ahol a két modell nem azonos

### 3.1. A három GHZ-eszköz emlékezete

A specifikációban az i-edik eszköz a saját eddigi kérdéseit és a mostani saját kérdését látja. A tárhelyen
(`ghz_certifies`) minden eszköz az összes korábbi kérdéshármast látja, a mostaniból csak a sajátját. **A tárhely tétele az
általánosabb:** a specifikáció eszköze olyan eszköz, amely a látottak egy részét nem használja. Ezért a specifikáció állítása
következik a tárhelyéből (`spec_ghzDevicesWin_iff` és `computable_ghzDevice`), fordítva viszont ez nem adódik közvetlenül.
A cikk mondata („three separate devices”) mindkét olvasatot megengedi. Az A.7. rész a helyi modellről azt mondja, hogy
táblázatát „on the basis of the earlier questions” rögzíti; ez a tárhely olvasata.

**A cikk 1.1-es változata** a 19(a) tételt így egészíti ki: „Mindegyik eszköz ismerheti az összes korábbi kérdést, a
mostaniból azonban csak a sajátját.” Ez a `ghz_certifies` olvasata, a cikk ezzel egyértelmű, és a 2. osztályú eltérés az
1.1-es változatban megszűnik. Az 1.1 még nem jelent meg; a fenti táblázat az 1.0-s változatra vonatkozik. A specifikáció
nem változott: a `spec_19a_GHZ` az 1.1-es mondatnak csak azt az esetét mondja ki, amelyben az eszköz a saját korábbi
kérdéseit használja. Az általánosabb állítást a tárhely `ghz_certifies` tétele bizonyítja.

A 19(b) GHZ-re vonatkozó alakja (`spec_19b_GHZ`) a specifikációban is a közös előzményt használja. Saját előzményű
eszközökre ezt az ekvivalenciát sem a specifikáció, sem a tárhely `ghz_iff` tétele nem mondja ki.

### 3.2. A véletlent használó bíró kérdései

A specifikáció bírájának kérdései is vannak, és megköveteli, hogy a kérdések is mérhetők, a kiszámítható bírónál pedig
kiszámíthatók legyenek. Az állítás azonban a kérdéseket nem használja: a verdikt mindig a viselkedés kezdőszeletéből
számol. A tárhely megfelelő tételében ezért csak a verdikt szerepel, vagyis formailag a tárhely tétele az általánosabb.
Tartalmi különbség nincs: ha egy bírónak csak verdiktje van, konstans kérdést hozzávéve a specifikáció bírája lesz belőle.
A cikk A.6. része a kérdésekről is felteszi, hogy események, a kérdező bíróról viszont a 21(e) külön szól. A specifikáció
írója ezt az `ambiguities.md` 13. pontjában modellezési határként jelzi.

## 4. Kisebb megjegyzések

- A `chsh_game_conditions` és a `ghz_game_conditions` véges állítás, ezért a `decide`, és vele a `trivial` is bizonyítja. Nem
  üresek (`negative/n09_chsh.lean`, `negative/n10_ghz.lean`), de az a kívánalom, hogy egyik állítás se legyen `trivial`-lal
  bizonyítható, rájuk nem teljesül. Az ürességvizsgálat ezt a kettőt név szerint kezeli.
- `spec_9`: a biztos cáfolhatóságból következik a határértékbeli igazolhatóság, ezért a „vagy” második ága nem ad többet.
  `spec_10` a `spec_9` megfordított alakja. A cikk is így fogalmaz.
- `spec_14`: a Δ¹₁-definícióban a komplementer feltétele függvény gráfjánál fölösleges, de ártalmatlan.
- `spec_21a`: a [0, 1]-en kívüli küszöböket a specifikáció megengedi. A bizonyítás ezt az egy esetet külön kezeli.
- `spec_22b`: az első rész következik a másodikból.

Ezek egy részét a külön munkamenetben készült visszafordítás is jelezte (`review.json`, `back_translation_notes`).

## 5. Amiről a specifikáció nem szól

A cikk B függelékéből a specifikáció a 2., 9., 10. pontot, a 14. következményét, valamint a 19(a)–(b), 21(a), 22(a)–(b)
részt írja le. A többi (köztük a 14(b) teljes alakja, a 19(c), a 19. valószínűségi változata, a 20., a 21(b)-től, a
22(c)-től) kívül esik rajta; ezekre ez a vizsgálat semmit nem tanúsít.

A `blind-spec-input.md` a 19. tétel valószínűségi változatában azt is kimondja, hogy a kérdések minden körben ugyanabból
az eloszlásból valók. A megjelent 1.0 változatban ez a kitétel nem szerepel. A 16 állítást ez nem érinti.

## 6. A második rész: előzetes megállapítások

A második rész második változata nyolc fájl (`Challenge2`, `2b`, `2c`, `3`, `3b`, `4`, `4b`, `4c`), befagyasztva az
`51f849d` commitban. A `Challenge2.lean` nem fordul le, és a többi mind erre épül, ezért hidak és megoldások még nincsenek.
Az alábbi pontok a befagyasztott szövegről szólnak, és a következő változaton újra meg kell nézni őket.

### 6.1. Eltérések

| Állítás | Specifikáció | Tárhely | A cikk mondata | Osztály |
| --- | --- | --- | --- | --- |
| 12., H4 | `H4 E` üres, ezért `spec_12_nonempty` **hamis**, `spec_12_H4` pedig az üres hipotézisről szól | `H4`, `trueArith_mem_H4`: nem üres | „a complete, consistent extension of PA” | 1 |
| 3. | `spec_3`, `spec_3_data`: `UniversalBinaryPrinter` **nem létezik**, az állítás üres | `Optimal`, `optimal_univ`: van ilyen gép | „a fixed universal machine” | 1 |
| 15., 18(d) | `spec_15_W`, `spec_15_O`, `spec_18d_O`: `PartialComputableIndexing` **nem létezik**, az állítás üres | a Mathlib `Code` felsorolása: `W`, `KleeneO` | „the binary relation computed by φ_e” | 1 |
| 22(d) | `spec_22d`, `spec_22d_halting`: `OracleProgramEnumeration` **nem létezik**, az állítás üres | `Jf`, `High`, `K_effLimitVerifiableRel_iff` | „x is high, that is, x′ ≥_T ∅″” | 1 |
| 21(d) | `spec_21d` **hamis**: a biztos cáfolhatóság helyén „a komplementer határértékben p megbízhatósággal igazolható” áll | `random_thm9`: csak az igazolhatóság | „Theorem 9, Corollary 10 and Theorem 14 also hold for computable judges using randomness if their reliability is p > 1/2.” | 1 és 3 |
| 15., W | `IsWellOrderingIndex`: nem kéri, hogy a ≤ b esetén a és b a mezőben legyen | `IsWellOrdering`: kéri | „the binary relation computed by φ_e is a well-ordering” | 2 |

A bizonyítások a `Refuted2.lean` fájlban vannak, a definíciók szó szerinti másolatával:
`no_completeConsistentExtension`, `isEmpty_universalBinaryPrinter`, `isEmpty_encodable_complexityClaim`,
`isEmpty_partialComputableIndexing`, `isEmpty_oracleProgramEnumeration`, `spec_21d_false`. A táblázat utolsó sorát nem
bizonyítottuk, az csak a két szöveg összevetése.

**H4.** A levezethetőség nyílt formulákat is ad (például x₀ = x₀), a definíció viszont azt kéri, hogy minden levezethető
formula az elméletben legyen, és az elméletben csak mondat lehet. Ez a kettő együtt nem teljesülhet.

**A három felsorolás.** Mindhárom definíció olyan teljes kiszámítható függvényt kér, amely az összes teljes kiszámítható
függvényre univerzális. Ilyen az átlós eljárás szerint nincs; a szokásos felsorolás függvényei parciálisak. A specifikáció
ürességvizsgálata ezt nem veszi észre (mind a nyolc fájlra 0 találatot ad), mert azt nem vizsgálja, hogy egy feltételként
szereplő szerkezetnek van-e példánya. Ezt a nem üres példák fogják mérni.

**`ComplexityClaim`.** A típus végtelen sorozatokat tartalmaz, ezért nem kódolható számokkal. A fordító itt példányt
hiányol, de ilyen példány nem létezhet (`isEmpty_encodable_complexityClaim`).

**`spec_21d`.** Az ellenpélda a 12. állítás H3 hipotézise: egyetlen, nem kiszámítható eleme van, és a komplementerét
kiszámítható módszer érme nélkül is igazolja határértékben. A cikk A.6. pontja csak azt mondja meg, mit jelent, hogy a bíró p
megbízhatósággal *igazol*; hogy mit jelent a biztos *cáfolás* véletlent használó bírónál, azt nem. A 21(d) mondata ezért ebben
a részében pontatlan.

**Ami az első változathoz képest megszűnt.** A `spec_17_thm9` már a kérdező szabály által előállított jegyzőkönyvekről szól,
az első változat cáfolata (`Refuted3.lean`) nem vonatkozik rá. Az `IsPiOneFormula` magja korlátos kvantorokat enged, mint a
tárhely `IsPi1` definíciója. A 2. osztályú eltérés ezzel megszűnt, és az MRDP-tétel már nem kell. Egy apró különbség maradt: a
specifikáció több ∀-t is enged a mag előtt, a tárhely pontosan egyet; az összevonást a tárhely `pi1_block` tétele adja.

### 6.2. A két változat állításonként

Az első változatban 56 tétel volt, a másodikban 84. Mind a 27, korábban „Not done” tétel megvan, és van két új mérhetőségi segédállítás. A
kért 81 név mind szerepel, egyik sem kétszer. Eltűnt: `spec_18c_limit` (nem kért név volt).

| Változás | Állítások |
| --- | --- |
| **Hamissá vált** | `spec_21d` (átírták); `spec_12_nonempty` (szövege azonos, a `CompleteConsistentExtensionPA` definíciója más) |
| **Üressé vált** | `spec_12_H4` (szövege azonos, ugyanazért) |
| **Gyengült** | `spec_18c`: két ekvivalencia helyett egy, „vagy”-gyal; hogy {χ} biztosan cáfolható, ha χ ≤_T x, már nem szerepel benne. A cikk mondata is „vagy”-ot ír. `spec_B1`, első sor: a két „igen” már nem kéri, hogy a módszer kiszámítható legyen; a cáfolhatóságra a `spec_19e` ezt kimondja. `spec_17_thm9`: a 10. következmény kimaradt; a cikk mondata nem is említi |
| **Erősödött** | `spec_12_H3` (H3 = {χ_T} is); `spec_17a_verdict`, `spec_17a_single` (a teljes jegyzőkönyvre is); `spec_19c` (ekvivalencia); `spec_21b_trivial` (megnevezett, egyetlen érmét használó bíró); `spec_B1`, a „nem” cellák (tetszőleges módszerre) |
| **Más tárgyról szól** | `spec_17_thm1a`, `spec_17_thm9`: válaszolókról, nem kérdés–válasz sorozatokról |
| **Csak felírás vagy típushiba javítása** | `spec_1b`, `spec_17a`, `spec_17b`, `spec_17c`, `spec_18a`, `spec_18b`, `spec_18c_thm9`, `spec_18d_every`, `spec_19_random`, `spec_19d`, `spec_19e`, `spec_20c`, `spec_20c_fixed`, `spec_20d`, `spec_20e`, `spec_22c` |
| **Azonos szöveg, megváltozott definíció** | `spec_11`, `spec_12_H1`, `spec_12_H2`, `spec_22_truths` (korlátos mag; a Π₁-felsorolás ismételhet); `spec_16_thm14`, `spec_18d`; `spec_20a`, `spec_20b`, `spec_20b_other` (a szabály Bool-értékű függvény) |
| **Változatlan** | `natSettledYesEvent_measurable`, `spec_1a`, `spec_16_certainty`, `spec_16_limit`, `spec_16_refutable`, `spec_16_thm1`, `spec_16_thm2`, `spec_16_thm9`, `spec_16_cor10`, `spec_19a_devices`, `spec_19c_necessary`, `spec_19c_nonlocal`, `spec_21b`, `spec_21c`, `spec_21c_general`, `spec_21d_fails`, `spec_21e`, `spec_22e` |

### 6.3. Az A.8. pont és a tárhely: előzetes összevetés

Az 1.1-es szöveg A.8. pontja nem érkezett meg a tárhelyhez. Az alábbi sorok azokból az idézetekből készültek, amelyeket a
specifikáció docstringjei „Appendix A.8” jelzéssel közölnek; hogy ezek pontosak és teljesek-e, nem tudjuk. Az eredeti
szöveggel az összevetést meg kell ismételni.

| Fogalom | Az idézet szerint | A tárhelyen | Eltérés |
| --- | --- | --- | --- |
| Π₁-mondat | ∀x δ(x), δ minden kvantora korlátos | `IsPi1`, `IsD0` | nincs |
| Peano-aritmetika | a rákövetkező, az összeadás, a szorzás és a rendezés axiómái, és indukció minden formulára | `baseAx` és az indukciós szabály; Hilbert-féle alak: `HProv` | a rendezés axiómái mások (`baseAx`) vagy a definíció (`hAx`); a kettő kapcsolata: `PAEquiv1`–`PAEquiv5` |
| KC | rögzített univerzális gép, konstans többlet; a program véges bináris szó | `Optimal`, `KCof` | a tárhely gépe véges szót ír ki; a specifikációé végtelen sorozatot is. Hogy az A.8. melyiket mondja, az eredeti szövegből dől el |
| φₑ | a parciális kiszámítható függvények szokásos felsorolása | Mathlib `Nat.Partrec.Code` | nincs |
| Kleene O | 1, 2^a, 3·5^e, növekvő kiszámítható határértékek, a legszűkebb ilyen rendszer | `OK`, `KleeneO` | nincs |
| ugrás | az x orákulummal megálló programok halmaza | `JumpSet`, `Jf`: program és bemenet párjai, ahol a kimenet 1 | más kódolás; az egyenértékűséget híd fogja kimondani |
| kiszámítható törvény | minden kezdőszelet valószínűsége két egész szám hányadosa, kiszámíthatóan | `ComputableLaw`: két természetes szám hányadosa | nincs érdemi |
