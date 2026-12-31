# Szerzői ellenőrző lap: a specifikáció és a cikk egyezése

A lapot Lakatos Róbert, a cikk szerzője töltötte ki 2026. december 30-án.

**Mit vetett össze?** A cikk mondatait a GPT-6 által írt specifikáció (`Challenge.lean`, SHA-256 `7f47ca36f8c6fa00fcbc7240b5944d23012eb4cbbe5700a2cd0199c6c23b1187`) rövid, köznyelvi leírásával. A Lean-kódot nem ellenőrizte. A leírást és a „Mire figyelj” részeket Claude (Claude Opus 5.6) írta, amely a cikk szövegét is.

**Az eredmény.** Mind a tíz fogalom és mind a kilenc állítás egyezik. A szerző megjegyzése: egyes pontokon lehetett volna pontosítani, de a rövid, átlátható, többnyire természetes nyelvű megfogalmazás miatt az egyezést igazoltnak tekinti.

**Korlátok.** A szerző nem független értékelő. A 19(a) tétel cikkbeli szövege az összevetés után egy mondattal bővült: „Mindegyik eszköz ismerheti az összes korábbi kérdést, a mostaniból azonban csak a sajátját.” Ez a tárhely tételének felel meg, amely a specifikációénál általánosabb.

## Fogalmak

| Fogalom | A cikk szerint | A specifikáció szerint | Ítélet |
| --- | --- | --- | --- |
| Viselkedés (A.1) | Egy ω végtelen 0–1 sorozat; véges kezdőszelete ω↾n. | Végtelen igen–nem sorozat; a kezdőszelet az első n tagjának listája. | Egyezik |
| Gép, K (A.1) | Van program, amely pontosan ω-t írja ki. | ω a Mathlib értelmében kiszámítható függvény. | Egyezik |
| Nem kiszámítható képesség, KK\_f (A.1) | Rögzített, nem kiszámítható f-re ω minden kérdésre f helyes értékét adja. | ω minden kérdésre f értékét adja. Azt, hogy f nem kiszámítható, az állítás köti ki. | Egyezik |
| Módszer (A.3) | Minden véges kezdőszelethez „igen” vagy „nem” ítéletet rendel. Effektív, ha kiszámítható. | Ugyanez: tetszőleges függvény, effektív esetben kiszámítható. | Egyezik |
| Határértékben igazolható (A.3) | Van olyan M, amelyre ω ∈ H pontosan akkor, ha M egy idő után végig „igen”-t mond. | Ugyanez, ugyanazzal a „pontosan akkor”-ral. | Egyezik |
| Biztosan cáfolható (A.3) | A komplementere biztosan igazolható. | Van olyan módszer, amely pontosan a H-n kívüli viselkedéseknél jelez valamikor. | Egyezik |
| Tanúformátum (B.13) | (Φ, H) pár: H nem üres, és Φ minden y ∈ H-ból kiszámítja f-et. | Ugyanez. Φ véges kezdőszeletből számol, és amit egyszer kiírt, azt hosszabb szeletnél sem változtatja meg. | Egyezik |
| Hiperaritmetikus (A.5) | Kiszámítható jólrendezés mentén egymásra épülő lekérdezések; a Suslin–Kleene-tétel szerint ez ugyanaz, mint a Δ¹₁. | Rögtön a Δ¹₁ alakot veszi definíciónak, f gráfjára. | Egyezik |
| Lokális modell, kitalálhatatlan kérdéssor (A.7) | A modell a korábbi kérdések alapján választáblázatot rögzít. A kérdéssor kitalálhatatlan, ha minden kiszámítható tippelő szabály legalább egyszer eltalálja a következő kérdést. | Ugyanez, két vagy három eszközre, véges sok kérdéssel és válasszal. | Egyezik |
| Véletlent használó bíró, P\_ω (A.6) | A válaszokon kívül szabályos érmedobásokat olvas. P\_ω annak a valószínűsége, hogy végleg megállapodik az „igen”-nél. | Ugyanez. A szabályos érme: minden n hosszú dobássor valószínűsége 2⁻ⁿ. | Egyezik |

Két helyen a megfogalmazás más, de a két alak egyenértékű:

- **Gép:** a Mathlib nem Turing-gépet, hanem ezzel egyenértékű programnyelvet használ. A cikk C.1. pontja ezt kimondja.
- **Hiperaritmetikus:** a két alak egyenértékűségét (Suslin–Kleene-tétel) a tárhely külön bizonyítja.

## Állítások

### 2. tétel

**Cikk:** A ¬K tulajdonság határértékben sem igazolható, sem kiszámítható, sem nem kiszámítható módszerrel.

**Specifikáció** (`spec_2`): Nincs olyan módszer, akár kiszámítható, akár nem, amely pontosan a nem kiszámítható viselkedéseknél állna be véglegesen az „igen”-re.

**Ítélet:** Egyezik

### 9. tétel

**Cikk:** Legyen H nem üres hipotézis, amely minden gépet kizár, és effektíven határértékben igazolható. Ekkor H kontinuum sok viselkedést tartalmaz. Ugyanez áll, ha H effektíven biztosan cáfolható.

**Specifikáció** (`spec_9`): Ha H nem üres, egyetlen kiszámítható elemet sem tartalmaz, és a két tesztelhetőség közül legalább az egyik teljesül, akkor H legalább kontinuum sok elemű.

**Mire figyelj:** A „legalább” itt „pontosan”-t jelent, mert kontinuumnál több viselkedés nincs.

**Ítélet:** Egyezik

### 10. következmény

**Cikk:** Ha egy nem üres, minden gépet kizáró hipotézis kontinuumnál kevesebb viselkedést enged meg, akkor effektíven sem határértékben nem igazolható, sem biztosan nem cáfolható. Speciálisan minden nem kiszámítható f-re a KK\_f tulajdonság effektíven határértékben sem igazolható.

**Specifikáció** (`spec_10`, `spec_10_KK`): A két mondat két külön állítás, ugyanezzel a tartalommal.

**Ítélet:** Egyezik

### 14. tétel, a következmény

**Cikk:** f-nek pontosan akkor van olyan tanúformátuma, amelyben H effektíven biztosan cáfolható, ha f hiperaritmetikus.

**Specifikáció** (`spec_14`): Ugyanez, minden f: ℕ → ℕ függvényre.

**Mire figyelj:** A specifikáció csak ezt a mondatot fedi le. A (b) rész ennél többet mond: nem hiperaritmetikus f-nek olyan formátuma sincs, amelyben H Σ¹₁-definiálható. Ezt a tárhely bizonyítja, de a specifikációban nem szerepel.

**Ítélet:** Egyezik

### 19(a) tétel

**Cikk:** Ha a z bemenet kitalálhatatlan, és egy lokális modell z-n minden fordulót megnyer, akkor a modell nem kiszámítható. A GHZ-játékban ez három külön eszközre is igaz: azok nem lehetnek mind gépek.

**Specifikáció** (`spec_19a`, `spec_19a_GHZ`): Az első mondat ugyanez, minden olyan játékra, amelyben minden táblázat veszít legalább egy kérdésen. A második mondatban minden eszköz csak a **saját** korábbi kérdéseit és a mostani saját kérdését látja.

**Mire figyelj:** Ez a legfontosabb olvasati kérdés. A tárhely tételében minden eszköz az **összes** korábbi kérdést láthatja, a mostaniból csak a sajátját. Ez az általánosabb tétel: a specifikáció változata következik belőle. A cikk mondata nem mondja meg, melyikre gondol. Mindkettő igaz.

**Ítélet:** Egyezik

### 19(b) tétel

**Cikk:** Ha G-ben minden kérdéshez van olyan táblázat, amely az összes többin nyer (ez a CHSH- és a GHZ-játékra teljesül), akkor z-n pontosan akkor nyer minden fordulót kiszámítható lokális modell, ha z nem kitalálhatatlan.

**Specifikáció** (`spec_19b`, `chsh_game_conditions`, `ghz_game_conditions`, `spec_19b_CHSH`, `spec_19b_GHZ`): Az általános állítás ugyanez. Külön kimondja, hogy a CHSH- és a GHZ-játék teljesíti a feltételeket, és mindkettőre az egyenértékűséget is.

**Mire figyelj:** A nyerési szabályokra. CHSH-nál a ⊕ b = x ∧ y, GHZ-nél a ⊕ b ⊕ c = x ∨ y, ahol a harmadik kérdés x ⊕ y. A specifikációban ugyanezek állnak.

**Ítélet:** Egyezik

### 21(a) tétel

**Cikk:** Ha van olyan a < b, hogy P\_ω ≥ b minden ω ∈ H-ra és P\_ω ≤ a minden ω ∉ H-ra, akkor H véletlen nélkül is igazolható határértékben. Ha a bíró kiszámítható, akkor effektíven is.

**Specifikáció** (`spec_21a`, `settledYesEvent_measurable`): Ugyanez, tetszőleges valós a < b számokra. Külön kimondja, hogy a „végleg igen” eseménynek van valószínűsége.

**Mire figyelj:** A specifikáció bírájának kérdései is vannak, de az állítás nem használja őket: a bíró a viselkedés egymás utáni válaszaiból ítél. A cikkben a kérdező bíróról külön pont szól, a 21(e).

**Ítélet:** Egyezik

### 22(a) tétel

**Cikk:** K határértékben igazolható valamely, nem kiszámítható módszerrel.

**Specifikáció** (`spec_22a`): Van olyan nem kiszámítható módszer, amely K-t határértékben igazolja.

**Ítélet:** Egyezik

### 22(b) tétel

**Cikk:** K effektíven határértékben nem igazolható. Sőt, ha egy kiszámítható módszer minden kiszámítható válaszadónál megállapodik az „igen”-nél, akkor van olyan véges kezdőszelet, amelynek minden folytatására „igen”-t mond.

**Specifikáció** (`spec_22b`): Mindkét mondat, ugyanezzel a tartalommal.

**Mire figyelj:** A „folytatás” a specifikációban véges folytatás, és magát a kezdőszeletet is magában foglalja.

**Ítélet:** Egyezik

## Amire ez az ellenőrzés nem terjed ki

A cikk többi számozott állításához nem készült független specifikáció. Ezeket a tárhely bizonyítja, de az egyezésüket a cikkel ez a lap nem vizsgálja:

- 1., 3–8., 11–13., 15–18. és 20. pont
- 14(a) és 14(b) külön
- 19(c)–(e) és a 19. tétel valószínűségi változata
- 21(b)–(e) és 22(c)–(e)

Ennek a lapnak az eredménye a szerző saját olvasata. Nem helyettesíti a folyóirat bírálóinak független véleményét.
