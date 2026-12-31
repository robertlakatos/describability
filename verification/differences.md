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

## 6. A második rész

A második rész nyolc fájl (`Challenge2`, `2b`, `2c`, `3`, `3b`, `4`, `4b`, `4c`). A `Challenge2.lean` a harmadik változat, a
többi hét a második; a szerző 2026. december 31-i közlése szerint ezek a végleges fájlok. Technikai javítások után mind a nyolc
lefordul. A kért 81 állításból 73 bizonyítva volt, és a Comparator elfogadta; 1 hamis, 7 üres. Az állításonkénti eredmény a 6.5.
pontban van. A 6.1. és a 6.2. pont a javítás előtti második változatról szól. A hiányzó állításokat pótló `Challenge5.lean` nem
fordul le (6.6. pont), a tíz utolsó állítást tartalmazó `Challenge6.lean` sem (6.9. pont). A kettőből hat állítás a hibás részektől
független: ezeket szó szerint kiemeltük (`Challenge5a.lean`, `Challenge6a.lean`), és a Comparator elfogadja őket. Azt, hogy a cikk
melyik mondatát fedi specifikált állítás, a 6.8. pont mutatja.

### 6.1. Eltérések

| Állítás | Specifikáció | Tárhely | A cikk mondata | Osztály |
| --- | --- | --- | --- | --- |
| 12., H4 (a 3. változatban megszűnt, lásd 6.4) | `H4 E` üres, ezért `spec_12_nonempty` **hamis**, `spec_12_H4` pedig az üres hipotézisről szól | `H4`, `trueArith_mem_H4`: nem üres | „a complete, consistent extension of PA” | 1 |
| 3. | `spec_3`, `spec_3_data`: `UniversalBinaryPrinter` **nem létezik**, az állítás üres | `Optimal`, `optimal_univ`: van ilyen gép | „a fixed universal machine” | 1 |
| 15., 18(d) | `spec_15_W`, `spec_15_O`, `spec_18d_O`: `PartialComputableIndexing` **nem létezik**, az állítás üres | a Mathlib `Code` felsorolása: `W`, `KleeneO` | „the binary relation computed by φ_e” | 1 |
| 22(d) | `spec_22d`, `spec_22d_halting`: `OracleProgramEnumeration` **nem létezik**, az állítás üres | `Jf`, `High`, `K_effLimitVerifiableRel_iff` | „x is high, that is, x′ ≥_T ∅″” | 1 |
| 21(d) | `spec_21d` **hamis**: a biztos cáfolhatóság helyén „a komplementer határértékben p megbízhatósággal igazolható” áll | `random_thm9`: csak az igazolhatóság | „Theorem 9, Corollary 10 and Theorem 14 also hold for computable judges using randomness if their reliability is p > 1/2.” | 1 és 3 |
| 15., W | `IsWellOrderingIndex`: nem kéri, hogy a ≤ b esetén a és b a mezőben legyen | `IsWellOrdering`: kéri | „the binary relation computed by φ_e is a well-ordering” | 2 |

A bizonyítások a `Refuted2.lean` fájlban vannak, a definíciók szó szerinti másolatával:
`no_completeConsistentExtension`, `isEmpty_universalBinaryPrinter`, `isEmpty_encodable_complexityClaim`,
`isEmpty_partialComputableIndexing`, `isEmpty_oracleProgramEnumeration`, `spec_21d_false`. A táblázat utolsó sora
csak a két szöveg összevetése; hogy a cikk mondatának két olvasata különböző halmazt ad, azt a 6.3. pont bizonyítja.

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

### 6.3. Az A.8. pont, a 17. tétel utáni bekezdés és a tárhely

A cikk 1.1-es változatának szövege a `blind-spec-feedback-2.md` fájlban van. A „Híd” oszlop tételei a `PaperA8.lean` fájl
`PaperA8` névterében vannak, a `Bridge2` kezdetűek a `Bridge2Arith.lean` és a `Bridge2Models.lean` fájlban.

| Fogalom | A.8. szerint | A tárhelyen | Híd | Eltérés |
| --- | --- | --- | --- | --- |
| Gép véletlennel | Φ^r(n) = x(n) minden n-re, r pénzfeldobás-sorozat | `Produces`, `coin half` | nem kell | nincs |
| Kiszámítható törvény | két **egész** szám hányadosa | `ComputableLaw`: két természetes szám hányadosa | `computableLaw_iff` | egyenértékű |
| Bonyolultság | rögzített univerzális gép, gépenként konstans többlet; F tételei „KC(x) > m” felsorolhatók és igazak | `Optimal`, `KCof`, `FormalSystemOf`; van ilyen gép: `optimal_univ` | nem kell | nincs. A tárhely gépe véges bitsorozatot ír ki; az A.8. nem mondja meg, mi a kimenet |
| Aritmetika, jelek | 0, rákövetkező, +, ·, =, < | `Term`, `Formula` | `Bridge2.holds_iff`, `Bridge2.un_surj` | nevesített változók helyett de Bruijn-indexek |
| Π₁-mondat | ∀x δ(x), δ kvantorai korlátosak | `IsPi1`, `IsD0` | nem kell | nincs |
| Peano-aritmetika | a rákövetkező, +, ·, < szokásos axiómái és teljes indukció | `baseAx` és indukciós szabály; `HProv` | `Bridge2.holds_PA_iff`; a tárhelyen `PAEquiv.hprov_iff_prov` | a rendezés axiómái mások, a kettő egyenértékű |
| Ellentmondásmentesség | nem vezethető le ellentmondás | `Prov`, a tárhely `H4`-ének feltétele | `PAEquiv.hprov_iff_prov` | nincs |
| φₑ | a szokásos felsorolás | Mathlib `Nat.Partrec.Code` | nem kell | nincs |
| A rendezés mezője | azok az a számok, amelyekre a ≤ a | `W`, `IsWellOrdering`: a ≤ b esetén a és b a mezőben van | `mem_W_iff`, `W_ne_WField`, `cor15_WField` | **a mondat kétféleképpen olvasható**, lásd lent |
| Kleene O | a legszűkebb rendszer a felsorolt tulajdonságokkal | `OK`, `KleeneO`, `ltO` | `isNotationSystem_O`, `O_least`, `ltO_trans` | nincs |
| Ugrás | az x-szel megálló programok halmaza | `JumpSet`: program–bemenet párok, ahol a kimenet 1 | `jump_equiv` | sok-egy értelemben egyenértékű |
| ∅′ | a megállási probléma | `JumpSet (fun _ => 0)` | `jump_zero_equiv` | sok-egy értelemben egyenértékű |
| A.6., emlékező válaszoló | a válasz a mostani kérdéstől is függ | `runM`, `answers` | nem kell | nincs |

**A rendezés mezője (2. osztály).** Az A.8. nem mondja meg, mi történik, ha a ≤ b igaz, de a vagy b nincs a mezőben. A tárhely
ilyenkor nem beszél jólrendezésről. A másik olvasatban csak a mezőre szorított reláció számít (`WField`). A két halmaz nem
ugyanaz (`W_ne_WField`), de a 15. következmény mindkettőre igaz (`cor15`, illetve `cor15_WField`).

**A 17. tétel utáni bekezdés.** A három pont a tárhely tételeiből következik (`after_thm17`), ha az első kettőben A = {0, 1}, mint a
17. tételben.

- Az első pont tetszőleges kódolható válaszhalmazra is igaz (`after_thm17_first`).
- **A második pont végtelen válaszhalmazra hamis** (`after_thm17_second_fails`, 3. osztály): a 13. állítás y* viselkedését adó
  válaszolók közt nincs kiszámítható, egy kiszámítható bíró biztosan cáfolja őket, és egyetlen válaszsorozatuk van, nem
  kontinuum sok. A bekezdésben nem szerepel, hogy a második pont a 0–1 válaszokra vonatkozik, a harmadik pont viszont
  kifejezetten természetes számokról szól. Ha a bekezdés A = {0, 1}-et a 17. tételből örökli, a mondat igaz, és a tárhely
  bizonyítja; ha az A.6. tetszőleges A halmazát érti alatta, akkor többet állít, mint ami igaz.
- A harmadik pont mindkét fele a tárhely tétele: `memory_thm14_iff`, `memory_thm14_iff_limit`.

A szerző a mondatot ezután pontosította (`blind-spec-feedback-3b.md`): „With yes–no answers: if H is non-empty, has no computable
element, and a computable judge verifies it in the limit or refutes it with certainty, then this judge can receive continuum many
different answer sequences from the elements of H (Theorem 9).” Ez az alak igaz, és a tárhely bizonyítja (`memory_thm9_limit`,
`memory_thm9_refutable`, `after_thm17`); a specifikáció `spec_17_thm9` állítása ugyanezt mondja.

A szerző az A.8. pontban is döntött: „the relation can hold only between elements of the field”. Ez pontosan a tárhely W-je
(`mem_W_iff`), a fenti kétértelműség megszűnt. A többi pontosított mondat összevetése a 6.7. pontban van.

### 6.4. A `Challenge2.lean` harmadik változata

Mind a kilenc tétele bizonyítva van (`Solution2.lean`), a Comparator és a nanoda elfogadja. Hamis vagy üres állítás nincs benne.

| Állítás | A 2. változathoz képest | A tárhely tétele | Osztály |
| --- | --- | --- | --- |
| `spec_1a`, `spec_1b` | változatlan | `CantorSpace.thm1a`, `thm1b` | – |
| `nonempty_ArithmeticEnumeration` | új állítás | nincs párja; bizonyítás: `Bridge2.nonempty_enumeration` | – |
| `spec_11` | változatlan | `Pi1Enum.lemma11a`, `lemma11b` | – |
| `spec_12_H1`, `spec_12_H2` | változatlan | `Pi1Enum.prop12_H1`, `prop12_H2` | – |
| `spec_12_H3` | a definícióban `classical`; a jelentés azonos | `Pi1Enum.prop12_H3` | – |
| `spec_12_H4` | a definíció változott; **már nem üres** | az utolsó lépés: `H4_excludes`; a cáfolhatóság: `Bridge2.H4_refutable` | 2, lásd lent |
| `spec_12_nonempty` | a definíció változott; **már igaz** | `Bridge2.H4_nonempty` | – |

**Ahol a modell más, mint a tárhelyé.**

- *Nevesített változók.* A specifikáció formuláiban a változóknak számnevük van; a tárhely de Bruijn-indexeket használ. Híd: `un`,
  `holds_iff`, `spec_trueInNat_iff`, `spec_isArithSentence_iff`.
- *Π₁-mondat.* A specifikáció több ∀-t is enged a korlátos mag előtt, és egyet sem követel meg; az A.8. egyet ír. A két felsorolás
  igazságban megfelel egymásnak: `exists_pi1Enum`, `sat_pi1Of`.
- *Levezethetőség.* A specifikáció logikai axiómái a **minden struktúrában igaz** formulák; a tárhely szabályokkal dolgozik. Az
  A.8. nem rögzíti a logikai kalkulust. A H4 biztos cáfolhatósága ezért nem a tárhely tételéből jön, hanem külön bizonyítás:
  `H4 E` egy Π⁰₁ osztály vetülete (Henkin-féle diagramok és kompaktság), `Bridge2Diagram.lean`. Azt, hogy a két H4 ugyanaz a halmaz,
  nem bizonyítottuk; ehhez a tárhely kalkulusának teljességi tétele kellene. A megoldásnak nincs rá szüksége.
- *Nem használt definíciók.* `ElementaryArithmeticAxioms`, `IsQuantifierFree`, `ArithmeticTruth`, `arithNumeral`: egy állításban sem
  szerepelnek.

**Üresség.** Az állítások egyetlen paraméterként szereplő szerkezete az `ArithmeticEnumeration`; van példánya. A `spec_1a` feltételei
kielégíthetők (`NonVacuity2.hyp_spec_1a`). A többi definícióra a `NonVacuity2.lean` ad példát és ellenpéldát.

### 6.5. A többi hét fájl és a teljes táblázat

A technikai javításokat a REPORT 27. köre sorolja fel. A megoldások: `Solution2b.lean`, `2c`, `3`, `3b`, `4`, `4b`. A `Challenge4c.lean`
két állítása üres, ezért ahhoz nincs megoldás és Comparator-beállítás sem.

**Hol más a specifikáció, mint a cikk vagy a tárhely.** Osztályok, mint a 2. pontban.

| Állítás | Eltérés | Osztály |
| --- | --- | --- |
| 3. (`spec_3`, `spec_3_data`) | Az univerzális gép definíciója teljes kiszámítható függvényt kér, ilyen gép nincs. A formális rendszer definíciója a típusa miatt nem is fordítható. A szerző engedélyével kimaradtak. A 3. tételről a specifikáció így semmit nem mond; a tárhelyen bizonyítva van. | 1 |
| 15., 18(d) O-ra (`spec_15_W`, `spec_15_O`, `spec_18d_O`) | A φₑ-felsorolás teljes függvény, ilyen felsorolás nincs. A specifikáció `Pi11Complete` fogalma viszont jó: a tárhely W-je és O-ja teljesíti (`NonVacuity2c.pi11Complete_examples`). | 1 |
| 22(d) (`spec_22d`, `spec_22d_halting`) | Az orákulumos programok felsorolása ugyanígy üres. A tárhelyen: `K_effLimitVerifiableRel_iff`, `K_verifiable_from_halting`. | 1 |
| 21(d) (`spec_21d`) | Hamis, mert a 9. tételnél „H biztosan cáfolható” helyett azt teszi fel, hogy H komplementere p megbízhatósággal igazolható határértékben. A `spec_21d_fails` igaz. | 1 és 3 |
| 6. | A specifikációban a törvény a véges szavakon értelmezett függvény, a tárhelyen mérték. A 6. tétel bizonyítása nem használja a kettő közötti megfeleltetést (`Bridge2b.exists_computable_law`). Az n = 0 eset is igaz. | – |
| 4., 13., 14., 18. | A Turing-funkcionál a specifikációban megtartja a kimenetet hosszabb szeleten; a tárhely az első kimenetet veszi. Egyenértékű. | – |
| 13., 14. | A mondatok nevesített változókkal vannak felsorolva, ezért ugyanaz a mondat több néven is szerepelhet. Híd: `Bridge2c.canonical_eq`. | – |
| 14., Σ¹₁ (`spec_16_thm14`) | A harmadik sorban nincs kérdező bíró, tehát a 14. tételt ismétli. | – |
| 17(a) | Az `spec_17a_verdict` és az `spec_17a_single` a teljes végtelen jegyzőkönyvből ítélő bírót is kizárja; ez több a cikk mondatánál. | – |
| 18(d) (`spec_18d_every`) | A docstring említi Kleene O-t, az állítás nem. A tárhelyen O-ra külön: `oracle_goes_beyond_chiO`. | 1, enyhe |
| 19(c) | A cikk feltétel nélkül mondja; a specifikáció hozzáteszi, hogy minden kérdést nyerjen meg valamelyik táblázat, és bizonyítva van, hogy ez szükséges. Ugyanez a REPORT 17. észrevétele (`local_wins_iff`). | 3 |
| 19(e), 20(e), B1 | A hipotézis a nyert–vesztett sorozatról szól, nem a kérdések és válaszok jegyzőkönyvéről; a tárhely a jegyzőkönyvre is kimondja. A 20(e) és a B1 „nyerni és veszteni is lehet” feltétele nem kell a bizonyításhoz. | – |
| 19(a), eszközök | Itt minden eszköz az összes korábbi kérdéspárt látja, mint a tárhelyen; az első rész modellje szűkebb volt (3.1). | – |
| 21(b), 22(e) | A 0 ≤ p és a p ≤ 1 feltételre nincs szükség. | – |

**Nem használt definíciók.** `BinaryPrinter`, `PrintsSequence` (a 3. tétel elhagyása óta), `MemoryConversation`, `memoryConversationPrefix`,
`EffectivelyQuestionVerifiableInLimit`, `EffectivelyQuestionRefutableWithCertainty`.

**Üresség.** A hat megoldott fájl minden paraméterként szereplő szerkezetének van példánya, a feltételek kielégíthetők, és a fontosabb
definíciókra van példa és ellenpélda is (`NonVacuity2b.lean`, `2c`, `3`, `3b`, `4`, `4b`). Két szerkezetnek nincs példánya:
`PartialComputableIndexing`, `OracleProgramEnumeration`. Az automatikus vizsgálat (`SpecLint*.lean`) ezt nem veszi észre: mind a
nyolc fájlra 0 találatot ad. `nonempty_…` nevű állítás csak a `Challenge2.lean` fájlban van.

**A 81 állítás.** A táblázat a kért neveket tartalmazza. Ezeken felül bizonyított és elfogadott négy segédállítás:
`nonempty_ArithmeticEnumeration`, `randomMachineOutputEvent_measurable`, `randomMachineAbilityEvent_measurable`,
`natSettledYesEvent_measurable`. „Híd: igen” azt jelenti, hogy a használt definíciókat a `Bridge*.lean` fájlok tételei kötik a
tárhelyhez, vagy a bizonyítás közvetlenül a definíciókból indul.

| Állítás | Fájl | Lefordul | Híd | Bizonyítás | Comparator | A hamisság vagy az üresség bizonyítása |
| --- | --- | --- | --- | --- | --- | --- |
| `spec_1a` | `2` | igen | igen | igen | igen | – |
| `spec_1b` | `2` | igen | igen | igen | igen | – |
| `spec_11` | `2` | igen | igen | igen | igen | – |
| `spec_12_H1` | `2` | igen | igen | igen | igen | – |
| `spec_12_H2` | `2` | igen | igen | igen | igen | – |
| `spec_12_H3` | `2` | igen | igen | igen | igen | – |
| `spec_12_H4` | `2` | igen | igen | igen | igen | – |
| `spec_12_nonempty` | `2` | igen | igen | igen | igen | – |
| `spec_4a` | `2b` | igen | igen | igen | igen | – |
| `spec_4b` | `2b` | igen | igen | igen | igen | – |
| `spec_4b_converse` | `2b` | igen | igen | igen | igen | – |
| `spec_4c` | `2b` | igen | igen | igen | igen | – |
| `spec_5` | `2b` | igen | igen | igen | igen | – |
| `spec_6` | `2b` | igen | igen | igen | igen | – |
| `spec_6_events` | `2b` | igen | igen | igen | igen | – |
| `spec_7a` | `2b` | igen | igen | igen | igen | – |
| `spec_7b` | `2b` | igen | igen | igen | igen | – |
| `spec_8` | `2b` | igen | igen | igen | igen | – |
| `spec_3` | `2b` | nem, kihagyva | – | nem: **üres** | – | `Refuted2.isEmpty_universalBinaryPrinter` |
| `spec_3_data` | `2b` | nem, kihagyva | – | nem: **üres** | – | `Refuted2.isEmpty_universalBinaryPrinter` |
| `spec_13_element` | `2c` | igen | igen | igen | igen | – |
| `spec_13_excludes` | `2c` | igen | igen | igen | igen | – |
| `spec_13_refutable` | `2c` | igen | igen | igen | igen | – |
| `spec_13_format` | `2c` | igen | igen | igen | igen | – |
| `spec_14a` | `2c` | igen | igen | igen | igen | – |
| `spec_14b` | `2c` | igen | igen | igen | igen | – |
| `spec_14_limit` | `2c` | igen | igen | igen | igen | – |
| `spec_14_sigma` | `2c` | igen | igen | igen | igen | – |
| `spec_15_W` | `2c` | igen | nincs értelme | nem: **üres** | nem adtuk be | `NonVacuity2c.partialComputableIndexing_isEmpty` |
| `spec_15_O` | `2c` | igen | nincs értelme | nem: **üres** | nem adtuk be | `NonVacuity2c.partialComputableIndexing_isEmpty` |
| `spec_16_certainty` | `3` | igen | igen | igen | igen | – |
| `spec_16_limit` | `3` | igen | igen | igen | igen | – |
| `spec_16_refutable` | `3` | igen | igen | igen | igen | – |
| `spec_16_thm1` | `3` | igen | igen | igen | igen | – |
| `spec_16_thm2` | `3` | igen | igen | igen | igen | – |
| `spec_16_thm9` | `3` | igen | igen | igen | igen | – |
| `spec_16_cor10` | `3` | igen | igen | igen | igen | – |
| `spec_16_thm14` | `3` | igen | igen | igen | igen | – |
| `spec_17a` | `3` | igen | igen | igen | igen | – |
| `spec_17a_verdict` | `3` | igen | igen | igen | igen | – |
| `spec_17a_single` | `3` | igen | igen | igen | igen | – |
| `spec_17b` | `3` | igen | igen | igen | igen | – |
| `spec_17c` | `3` | igen | igen | igen | igen | – |
| `spec_17_thm1a` | `3` | igen | igen | igen | igen | – |
| `spec_17_thm9` | `3` | igen | igen | igen | igen | – |
| `spec_18a` | `3` | igen | igen | igen | igen | – |
| `spec_18b` | `3` | igen | igen | igen | igen | – |
| `spec_18c` | `3` | igen | igen | igen | igen | – |
| `spec_18c_thm9` | `3` | igen | igen | igen | igen | – |
| `spec_18d` | `3` | igen | igen | igen | igen | – |
| `spec_18d_every` | `3` | igen | igen | igen | igen | – |
| `spec_17_thm14` | `3b` | igen | igen | igen | igen | – |
| `spec_18d_O` | `3b` | igen | nincs értelme | nem: **üres** | nem adtuk be | `NonVacuity3b.oracleProgramEnumeration_isEmpty`, `partialComputableIndexing_isEmpty` |
| `spec_18e` | `3b` | igen | igen | igen | igen | – |
| `spec_19a_devices` | `4` | igen | igen | igen | igen | – |
| `spec_19c` | `4` | igen | igen | igen | igen | – |
| `spec_19c_necessary` | `4` | igen | igen | igen | igen | – |
| `spec_19c_nonlocal` | `4` | igen | igen | igen | igen | – |
| `spec_19d` | `4` | igen | igen | igen | igen | – |
| `spec_19e` | `4` | igen | igen | igen | igen | – |
| `spec_20a` | `4` | igen | igen | igen | igen | – |
| `spec_20b` | `4` | igen | igen | igen | igen | – |
| `spec_20b_other` | `4` | igen | igen | igen | igen | – |
| `spec_20c` | `4` | igen | igen | igen | igen | – |
| `spec_20c_fixed` | `4` | igen | igen | igen | igen | – |
| `spec_20d` | `4` | igen | igen | igen | igen | – |
| `spec_20e` | `4` | igen | igen | igen | igen | – |
| `spec_19_random` | `4` | igen | igen | igen | igen | – |
| `spec_B1` | `4` | igen | igen | igen | igen | – |
| `spec_21b` | `4b` | igen | igen | igen | igen | – |
| `spec_21b_trivial` | `4b` | igen | igen | igen | igen | – |
| `spec_21c` | `4b` | igen | igen | igen | igen | – |
| `spec_21c_general` | `4b` | igen | igen | igen | igen | – |
| `spec_21d` | `4b` | igen | igen | nem: **hamis** | nem adtuk be | `Refuted2.lean`; azóta kivezetve, helyette `Challenge5a.lean` |
| `spec_21d_fails` | `4b` | igen | igen | igen | igen | – |
| `spec_21e` | `4b` | igen | igen | igen | igen | – |
| `spec_22c` | `4b` | igen | igen | igen | igen | – |
| `spec_22e` | `4b` | igen | igen | igen | igen | – |
| `spec_22_truths` | `4b` | igen | igen | igen | igen | – |
| `spec_22d` | `4c` | igen | nincs értelme | nem: **üres** | nem adtuk be | `Empty4c.isEmpty_oracleProgramEnumeration` |
| `spec_22d_halting` | `4c` | igen | nincs értelme | nem: **üres** | nem adtuk be | `Empty4c.isEmpty_oracleProgramEnumeration` |

### 6.6. A `Challenge5.lean`

*A `Challenge5.lean` és a `Refuted5.lean` azóta a `history` mappában van. Három állítása (`spec_21d_thm9`, `spec_21d_cor10`,
`spec_21d_thm14`) szó szerint átkerült a `Challenge5a.lean`-be; ezeket a Comparator elfogadja. Az alábbi leírás a 28. kör állapota.*

A fájl a hiányzó 13 állítást pótolná, és kilenc `nonempty_…` állítást is tartalmaz. **Nem fordul le**: a fordító 11 hibát ad
(`fordito-uzenetek-4.md`), ezek három okra vezethetők vissza.

1. A `KleeneNotationSystem` egyik mezőjének a neve `notation`, ez a Lean kulcsszava.
2. A `BinaryPrinter` típusnak nincs `Primcodable` példánya, pedig a `UniversalBinaryPrinter` használja.
3. Az `OracleJump` definíciójához hiányzik az eldönthetőség.

A 25. feladat B. pontja csak a harmadik javítását engedi (`open Classical`, `noncomputable`). Az első egy mezőnév, a második egy
típus kódolásának megadása. Mindkettő a specifikáció írójára tartozik, ezért a fájlt nem módosítottuk. Híd, megoldás,
Comparator-beállítás és ellenpróba emiatt nem készült: ezek csak lefordult fájlhoz készülhetnek.

Azt viszont, hogy az állítások igazak-e, a definíciók másolatán bebizonyítottuk (`Refuted5.lean`). A másolat szó szerinti, a három
fenti ponttól eltekintve. A `UniversalBinaryPrinter` eredménye minden lehetséges kódolásra szól. A „Hozzánk kötve” oszlop azt
mutatja, hogy a bizonyítás a tárhely tételéből vagy fogalmaiból indul-e.

| Állítás | Lefordul | Hozzánk kötve | Eredmény a másolaton | Comparator | Tétel (`Frozen5`) |
| --- | --- | --- | --- | --- | --- |
| `spec_3` | nem | nem | **üres** | nem futott | `nonempty_UniversalBinaryPrinter_false`, `spec_3_empty` |
| `spec_3_data` | nem | nem | **üres** | nem futott | ugyanaz |
| `spec_15_W` | nem | igen | **hamis** | nem futott | `spec_15_W_false` |
| `spec_15_O` | nem | igen | **hamis** | nem futott | `spec_15_O_false` |
| `spec_18c_refutable` | nem | igen | **hamis** | nem futott | `spec_18c_refutable_false` |
| `spec_18c_limit` | nem | igen | **hamis** | nem futott | `spec_18c_limit_false` |
| `spec_18d_O` | nem | nem | igaz, de O-ról semmit nem mond | nem futott | `spec_18d_O_true`, `spec_18d_all` |
| `spec_21d_thm9` | nem | igen | igaz | nem futott | `spec_21d_thm9_true` |
| `spec_21d_cor10` | nem | igen | igaz | nem futott | `spec_21d_cor10_true` |
| `spec_21d_thm14` | nem | igen | igaz | nem futott | `spec_21d_thm14_true` |
| `spec_21e_computable` | nem | igen | **hamis** | nem futott | `spec_21e_computable_false` |
| `spec_22d` | nem | igen | **hamis** | nem futott | `spec_22d_false` |
| `spec_22d_halting` | nem | nem | igaz, minden felsorolásra | nem futott | `spec_22d_halting_true` |

A `spec_21d_…` három állítása csak olyan definíciót használ, amely a korábbi, lefordult fájlokban van.

**Az okok.**

- *3. tétel.* Az univerzális gép kimenete most is teljes kiszámítható függvény. Ilyen gép átlós érv miatt nem tud minden kiszámítható
  sorozatot kiírni (`not_all_printed`).
- *15. következmény, 22(d).* A két felsorolás már nem üres, mert az univerzalitás feltétele kimaradt. Így viszont az a felsorolás is
  megengedett, amelyben egy program sem áll meg. Ezzel W üres, a jelölésrendszerek közös része felsorolható, és minden orákulum
  magas fokú.
- *15. következmény, két további eltérés.* A `WellOrderingIndex` nem kéri, hogy bármely két elem összehasonlítható legyen
  (`wellOrderingIndex_not_linear`). A `KleeneNotationSystem` határérték-záradékából hiányzik, hogy φₑ(n) <_O 3·5^e.
- *18(c).* A feltétel azt kéri, hogy ω pontosan akkor legyen χ, ha minden n-re van jóváhagyott véges része. A biztos cáfolathoz az
  kellene, hogy minden más ω-t egy véges része kizárjon. Ellenpélda: χ a megállási probléma, x = 0.
- *21(e).* A `ComputableQuestioningJudge` nem kéri, hogy az eljárás kitartson a válasza mellett. Ezért minden kérdező bíró
  „kiszámítható” (`every_judge_computable`).

**A `nonempty_…` állítások.** A `nonempty_UniversalBinaryPrinter` hamis, a `nonempty_ComplexityFormalSystem` üres. A többi hét igaz:
`IsFairCoinMeasure`, `PartialComputableIndexing`, `KleeneNotationSystem`, `ComputableRandomizedMethod`, `ComputableQuestioningJudge`,
`RandomizedQuestioningJudge`, `OracleProgramEnumeration`.

A régi állítások közül a hamis `spec_21d`-t a 29. körben kivettük a `Challenge4b.lean`-ből, a csak általa használt
`HasRandomizedNatRefutableWitnessFormat` definícióval együtt: helyette a `Challenge5a.lean` három állítása és a `spec_21d_fails` áll.
Az üresek (`spec_15_W`, `spec_15_O`, `spec_18d_O`, `spec_22d`, `spec_22d_halting`) a helyükön maradtak, mert az új változatukat a
Comparator még nem fogadhatta el (6.9. pont).

### 6.7. A végleges mondatok és a tárhely

A mondatok a `blind-spec-feedback-4.md` fájlból valók. **Egyik sem állít többet, mint amit a tárhely bizonyít.** Néhány mondat eddig
csak részletekben volt meg; ezeket a `PaperB.lean` mondja ki, a tárhely tételeiből.

| Mondat | Tétel | Megjegyzés |
| --- | --- | --- |
| A.8., bonyolultság | `Chaitin.Optimal`, `optimal_univ`, `FormalSystemOf` | van ilyen gép |
| A.8., a rendezés mezője | `W`, `PaperA8.mem_W_iff` | a végleges mondat a tárhely olvasata |
| A.8., Kleene O | `PaperA8.isNotationSystem_O`, `O_least`, `ltO_trans` | – |
| A.8., ugrás | `PaperA8.jump_equiv`, `jump_zero_equiv` | sok-egy értelemben egyenértékű |
| B.3., első mondat | `Chaitin.thm3_optimal` | a tárhely erősebb: minden m ≥ c_F-re |
| B.3., a megfigyelt adatok | `Chaitin.thm3_optimal_data` | – |
| B.15., W | `pi11_complete_W`, `not_sigma11_W`, `chiW_not_hyperarithmetic`, `cor15` | – |
| B.15., O | `pi11_complete_O`, `not_sigma11_O`, `chiO_not_hyperarithmetic`, `cor15_O` | – |
| B.18(c), {χ} biztosan cáfolható | `Oracle.singleton_refutable_iff` | külön ekvivalencia |
| B.18(c), {χ} határértékben igazolható | `Oracle.singleton_limit_iff` | külön ekvivalencia |
| B.18(c), a 9. tétel x-re | `Oracle.thm9_rel_refutable`, `thm9_rel_limit` | – |
| B.18(d), első mondat | `Oracle.thm14_rel_iff`; `Bridge3.rel_format_refutable_iff`, `rel_format_limit_iff` | Φ az x-ből vagy x nélkül is kiszámítható lehet |
| B.18(d), minden f; O | `Oracle.every_function_certifiable`, `oracle_goes_beyond_chiO` | – |
| B.21(d), 1–3. mondat | `random_thm9`, `random_cor10`, `random_thm14_iff`; p ≤ 1 nélkül: `PaperB.b21d_first`, `b21d_second`, `b21d_third` | a tárhely p ≤ 1-et feltesz; nem üres H-nál ez következik |
| B.21(d), 1 valószínűség | `thm9_fails_almostSure` | – |
| B.21(e), ugyanazok a pénzfeldobás-sorozatok | `exists_passive`; kiszámítható bíróra `PaperB.b21e_computable` | – |
| B.21(e), „all this” | (a), (b): `intGap_iff`, `intEffGap_iff`, `int_random_notK`; (c): `intEffAlmostSure_iff`, `PaperB.b21e_c`; (d): `int_random_thm9`, `PaperB.b21e_cor10`, `b21e_thm14` | (c) és (d) egy része eddig nem volt kimondva |
| B.22(d), első mondat | `HighOracle.K_effLimitVerifiableRel_iff`; az A.8. ugrásával `PaperB.b22d_first` | a kettős ugrásra eddig nem volt kimondva |
| B.22(d), a megállási probléma | `HighOracle.K_verifiable_from_halting`, `PaperB.b22d_second` | – |

### 6.8. A cikk 22 számozott állítása és a specifikáció

„Fedve”: van olyan specifikált állítás, amely a mondatot kimondja, bizonyítva van, és a Comparator elfogadja. Az állítások nevei
elől a `spec_` elmaradt.

| Állítás | Rész | Specifikált állítás | Fedve |
| --- | --- | --- | --- |
| 1. tétel | (a), (b) | `1a`; `1b` | igen |
| 2. tétel | – | `2` | igen |
| 3. tétel | mindkét mondat | nincs elfogadott; a `Challenge6.lean` `3` és `3_data` állítása bizonyítva, de a fájl nem fordul le | **nem** |
| 4. tétel | (a), (b), a (b) megfordítása, (c) | `4a`; `4b`; `4b_converse`; `4c` | igen |
| 5. tétel | – | `5` | igen |
| 6. tétel | az állítás; az eseményekre | `6`; `6_events` | igen |
| 7. lemma | (a), (b) | `7a`; `7b` | igen |
| 8. lemma | – | `8` | igen |
| 9. tétel | igazolható; cáfolható | `9` | igen |
| 10. következmény | általános; KK_f | `10`; `10_KK` | igen |
| 11. lemma | – | `11` | igen |
| 12. állítás | H1–H4, a 4. táblázat; H4 nem üres | `12_H1`, `12_H2`, `12_H3`, `12_H4`; `12_nonempty` | igen |
| 13. állítás | egy elem; gépek kizárása; cáfolható; formátum | `13_element`; `13_excludes`; `13_refutable`; `13_format` | igen |
| 14. tétel | (a), (b), a jellemzés három alakja | `14a`; `14b`; `14`, `14_limit`, `14_sigma` | igen |
| 15. következmény | W; O | nincs elfogadott; a `Challenge6b.lean` `15_W` és `15_O` állítása bizonyítva, de a fájl a `Challenge6.lean`-re épül | **nem** |
| 16. tétel | három fogalom; a következmények | `16_certainty`, `16_limit`, `16_refutable`; `16_thm1`, `16_thm2`, `16_thm9`, `16_cor10`, `16_thm14` | igen |
| 17. tétel | (a), (b), (c); a tétel utáni bekezdés | `17a`, `17a_verdict`, `17a_single`; `17b`; `17c`; `17_thm1a`, `17_thm9`, `17_thm14` | igen |
| 18. állítás | (a), (b) | `18a`; `18b` | igen |
| | (c), {χ} | `18c`; `Part6.18c_refutable`, `Part6.18c_limit` | igen |
| | (c), a 9. tétel x-re | `18c_thm9` | igen |
| | (d) | `18d`; `18d_every` | igen; Kleene O-t név szerint csak a `Challenge6b.lean` mondja ki (`18d_O`, bizonyítva, nem elfogadott), de a `18d_every` minden f-ről szól |
| | (e) | `18e` | igen |
| 19. tétel | (a), a három eszköz is | `19a`, `19a_GHZ`, `19a_devices` | igen |
| | (b), CHSH, GHZ | `19b`, `19b_CHSH`, `19b_GHZ`, `chsh_game_conditions`, `ghz_game_conditions` | igen |
| | (c), (d), (e) | `19c`, `19c_necessary`, `19c_nonlocal`; `19d`; `19e` | igen |
| | valószínűségi változat | `19_random` | igen, **egy mondat kivételével**: „The condition of a common distribution cannot be dropped” |
| 20. tétel | (a), (b), (c), (d), (e) | `20a`; `20b`, `20b_other`; `20c`, `20c_fixed`; `20d`; `20e` | igen |
| | B1. táblázat, 15 cella | `B1` | igen |
| 21. tétel | (a), (b), (c) | `21a`; `21b`, `21b_trivial`; `21c`, `21c_general` | igen |
| | (d), az első három mondat | `Part5.21d_thm9`, `Part5.21d_cor10`, `Part5.21d_thm14` | igen |
| | (d), az utolsó mondat | `21d_fails` | igen |
| | (e), tetszőleges bíró | `21e` | igen |
| | (e), kiszámítható bíró | `Part6.21e_computable` | igen |
| 22. tétel | (a), (b), (c), (e) | `22a`; `22b`; `22c`; `22e` | igen |
| | (d), mindkét mondat | nincs elfogadott; a `Challenge6b.lean` `22d` és `22d_halting` állítása bizonyítva, de a fájl a `Challenge6.lean`-re épül | **nem** |
| | az igaz mondatok sorozata | `22_truths` | igen |

**Összegzés.** A 22 számozott állításból 18 teljesen fedve van. Kettőt semmi nem fed: a 3. tételt és a 15. következményt. Kettőt csak
részben: a 19. és a 22. tételt. Ha a `Challenge6.lean` lefordulna, csak a 19. tétel egy mondata maradna ki.

**Amit egyetlen elfogadott specifikált állítás sem mond ki:** a 3. tétel; a 15. következmény; a 19. tétel valószínűségi változatának a
közös eloszlásról szóló mondata; a 22(d). Kleene O felismerése a 18(d)-ben csak közvetve szerepel.

A közös eloszlásról szóló mondatot a feladatleírás (`blind-spec-input-2.md`) kifejezetten kivette a kért állítások közül. A tárhelyen
sem volt meg; most bizonyítva van (`Bell.b19_never_hits`, `Bell.b19_common_law_needed` a `BellRandom.lean`-ben). A többi felsorolt mondatot a tárhely bizonyítja
(6.7. pont), csak független specifikáció nem szól róluk.

A bizonyításokhoz fűzött magyarázatok és a számozatlan mondatok (például a B.9. megjegyzése Kreisel eredményéről, vagy az A.7.
mondata, hogy a CHSH- és a GHZ-játék klasszikus értéke 3/4) nem voltak a kért állítások között. Az utóbbi a tárhelyen `chsh_value` és
`ghz_value`.

### 6.9. A `Challenge6.lean` és a `Challenge6b.lean`

A két fájl együtt a hátralévő tíz állítást adja. **Mind a tíz név pontosan egyszer szerepel**: `spec_3` és `spec_3_data` a
`Challenge6.lean`-ben, a másik nyolc a `Challenge6b.lean`-ben. Ugyanazt a fogalmat egyik sem definiálja másodszor.

**A `Challenge6.lean` nem fordul le** (`fordito-uzenetek-5.md`). Két oka van, mindkettő a `runRegisterMachineFuel` definícióban.

1. Öt helyen a `{state with pc := …, registers := …}` kifejezés több sorba van törve, és a második mező kevésbé van behúzva, mint
   az első. A Lean ezt nem olvassa el. A jelek helyesek, csak a sortörés rossz.
2. A `program.get? state.pc` jelölés megszűnt; a mai alakja `program[state.pc]?`.

A második az engedélyezett javítások közé tartozik, a sortörés nincs a listán. Egymagában a második nem elég, ezért a fájlhoz nem
nyúltunk. A `Challenge6b.lean`-nek saját hibája nincs, csak a `Challenge6.lean` importja akad el.

**A két pont javítása után mindkét fájl hibátlan.** Ezt egy munkapéldányon néztük meg, amely nincs a tárhelyen: a fordító hibát nem
ad, az ürességvizsgálatnak nincs lelete, és a Comparator a `nanoda` kernellel mindkét megoldást elfogadja (7 és 8 állítás).

A tárhelyen ez van belőle:

- `Challenge6a.lean`: a `Challenge6b.lean` három állítása és egy definíciója, amely a `Challenge6.lean`-t nem használja, szó szerint. Ezek
  teljes értékű, elfogadott állítások.
- `Bridge6*.lean`, `Solution6.lean`, `Solution6b.lean`: a többi állítás bizonyítása a definíciók másolatán. Az `extract-check.py` ellenőrzi,
  hogy az állítások és a definíciók a fenti két ponttól eltekintve szó szerintiek.

| Állítás | Fájl | Lefordul | Hozzánk kötve | Eredmény | Comparator | Amire a bizonyítás épül |
| --- | --- | --- | --- | --- | --- | --- |
| `spec_3` | `6` | nem | igen | igaz | csak a munkapéldányon | `Machine6.exists_printer`, `Bridge6.berry` |
| `spec_3_data` | `6` | nem | igen | igaz | csak a munkapéldányon | `spec_3` |
| `spec_15_W` | `6b` | nem | igen | igaz | csak a munkapéldányon | `Bridge6.complete_W` |
| `spec_15_O` | `6b` | nem | igen | igaz | csak a munkapéldányon | `Bridge6.complete_O` |
| `spec_18c_refutable` | `6b`, `6a` | `6a`: igen | igen | igaz | elfogadta | `Oracle.singleton_refutable_iff` |
| `spec_18c_limit` | `6b`, `6a` | `6a`: igen | igen | igaz | elfogadta | `Oracle.singleton_limit_iff` |
| `spec_18d_O` | `6b` | nem | igen | igaz | csak a munkapéldányon | `Bridge3.rel_format_refutable_iff`, `rel_format_limit_iff` |
| `spec_21e_computable` | `6b`, `6a` | `6a`: igen | igen | igaz | elfogadta | `PaperB.b21e_computable` |
| `spec_22d` | `6b` | nem | igen | igaz | csak a munkapéldányon | `HighOracle.K_effLimitVerifiableRel_iff`, `Machine6.jump_equiv` |
| `spec_22d_halting` | `6b` | nem | igen | igaz | csak a munkapéldányon | `Machine6.high_halting` |

Hamis vagy üres állítás a tíz között nincs.

**Hogyan kötődnek a definíciók a tárhelyhez.** A specifikáció egy konkrét regisztergépet ad meg, és annak a programjait számozza. A tárhely a
Mathlib programjait használja.

- *Számozás.* A két számozás között mindkét irányban van kiszámítható, egy-egy értelmű fordítás (`Machine6.exists_toCode`,
  `exists_ofCode`). Ehhez be kellett látni, hogy a gép minden primitív rekurzív függvényt ki tud számítani, és hogy az értelmezője
  kiszámítható.
- *W.* A két W egymásra visszavezethető (`Machine6.mem_W_iff`).
- *Kleene O.* A specifikáció O-ja az összes jelölésrendszer metszete, ez megegyezik az induktív definícióval (`Machine6.kleeneO_iff`). A program
  száma része a jelölésnek, ezért a két O közti fordításhoz Kleene rekurziós tétele kell (`Machine6.exists_translation`).
- *KC.* A specifikáció univerzális gépén minden kiszámítható f-hez van program, amely j darab egyesre f(j)-t írja ki
  (`Machine6.exists_printer`). A 3. tétel bizonyítása ebből Berry és Chaitin gondolatmenete.
- *Ugrás.* A specifikáció programjai az orákulum véges kezdőszeletein futnak; ez ugyanaz, mint a teljes orákulummal futni
  (`Machine6.halts_iff`). Az így kapott ugrás és a tárhelyé egymásból kiszámítható (`Machine6.jump_equiv`).
