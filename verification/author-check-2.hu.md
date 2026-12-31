# Szerzői ellenőrző lap, második rész: a többi számozott állítás

A lapot Lakatos Róbert, a cikk szerzője töltötte ki 2026. december 31-én. Az első rész az `author-check.hu.md`.

**Mit vetett össze?** A cikk mondatait a formális állítások rövid, köznyelvi leírásával. A Lean-kódot nem ellenőrizte. A leírást Claude (Claude Opus 5.6) írta, amely a cikk szövegét is.

**Hogyan készült?** Két menetben:

- **A. rész.** A szerző ezeket a sorokat akkor töltötte ki, amikor az állításokhoz még nem volt független specifikáció. A leírás a tárhely tételei alapján készült. A specifikáció elkészülte után Claude átnézte, hogy a leírás arra is érvényes-e. Ide csak azok a sorok kerültek, amelyekre igen.
- **B. rész.** Ezeket a szerző a kész specifikáció (`Challenge2.lean` – `Challenge6b.lean`) leírásával vetette össze. Itt vannak azok a sorok, amelyekben a két leírás eltért, és amelyek az első menetben nyitva maradtak.

**Az eredmény.** Minden sor egyezik. Az első résszel együtt ez a cikk mind a 22 számozott állítását lefedi. A szerző megjegyzése a 4. tételhez: „Feltéve ha biztosan valódi véletlen generálásról van szó.”

**Korlátok.** A szerző nem független értékelő. A lap a saját olvasatát rögzíti; nem a Lean-kód ellenőrzése, és nem helyettesíti a folyóirat bírálóinak véleményét.

## A. rész

### Fogalmak

| Fogalom | A cikk szerint | A formális állítás szerint | Ítélet |
| --- | --- | --- | --- |
| Biztosan igazolható (A.3) | Van olyan M, amely ω ∈ H esetén véges sok lépés után „igen”-t mond, ω ∉ H esetén pedig soha. | ω pontosan akkor eleme H-nak, ha M valamelyik kezdőszeletnél „igen”-t mond. | Egyezik |
| Kiszámítható törvény és eltérés (A.1, B.6) | A törvény valószínűségi mérték. Az eltérés az első n megfigyelés valószínűségeiben mutatkozó különbségek összegének a fele. | Az eltérés képlete ugyanez. Egy törvény kiszámítható, ha egy program minden kezdőszelet valószínűségét megadja törtként. | Egyezik |
| Kérdező bíró, emlékező válaszadó (A.6) | A bíró az addigi átiratból választ kérdést és hoz ítéletet. Az emlékező válaszadó válasza az összes eddigi kérdéstől függ. | Ugyanez. Az eddigi kérdések közé a mostani is beszámít. | Egyezik |
| x-ből kiszámítható, x-relatív (A.6) | χ kiszámítható az x adatsor ismeretében; az x-relatív fogalmakban a módszer x-ből számítható ki. | Ugyanez; a gép x-nek mindig csak véges szeletét olvassa. | Egyezik |
| Klasszikus érték, c(G, ν) (A.7) | A legnagyobb nyerési valószínűség, amelyet egy rögzített választáblázat a ν szerint sorsolt kérdésen elér. | Ugyanez. | Egyezik |
| ν-sztochasztikus kérdéssor (A.7) | Semmilyen kiszámítható szabály, amely minden forduló előtt kérdések egy halmazát nevezi meg, nem talál tartósan ritkábban a vártnál. | Minden ilyen szabályra és minden ε > 0-ra: egy idő után n forduló találatszáma legfeljebb εn-nel marad el a várttól. | Egyezik |
| p-megbízható igazolás (A.6) | ω ∈ H esetén P\_ω ≥ p, ω ∉ H esetén P\_ω ≤ 1 − p. | Ugyanez. | Egyezik |

### Egyetlen válaszadó

| Pont | A cikk szerint | A formális állítás szerint | Ítélet |
| --- | --- | --- | --- |
| 1. tétel | (a) Minden nem üres, biztosan igazolható H-ban van kiszámítható sorozat. (b) K sem nem igazolható biztosan, sem nem cáfolható biztosan. | (a) Ugyanez, tetszőleges módszerre. (b) Sem K, sem a komplementere nem igazolható biztosan; ez ugyanazt jelenti. | Egyezik |
| 7. lemma | (a) Az effektíven határértékben igazolható H megszámlálható sok Π⁰₁-osztály uniója. (b) Az effektíven biztosan cáfolható H maga is Π⁰₁-osztály. | Ugyanez. | Egyezik |

### Kérdező és orákulumos bíró

| Pont | A cikk szerint | A formális állítás szerint | Ítélet |
| --- | --- | --- | --- |
| 16. tétel | Emlékezet nélküli válaszadónál a kérdező bíró pontosan ugyanazt igazolja és cáfolja, mint a passzív, tetszőleges és kiszámítható bíró esetén is. Ezért az 1., 2., 9., 10. és 14. pont rá is érvényes. | Ugyanez; mind az öt átvitt eredmény külön tétel. | Egyezik |
| 17(a) | Minden σ válaszadóhoz van olyan nem kiszámítható σ′, amely ugyanazt az átiratot adja. Az átiratból ezért sem a nem kiszámítható válaszadók, sem egyetlen válaszadó nem jelölhető ki. | Ugyanez, három tételben. A teljes, végtelen átiratra is igaz. | Egyezik |
| 17(b) | Nincs olyan ítélő, amely egyetlen kiszámítható válaszadónál sem állapodik meg az igennél, de minden olyannál megteszi, amelynek a válaszsorozata nem kiszámítható. | Ugyanez, tetszőleges kérdezési szabályra. | Egyezik |
| 17(c) | A 2. tétel akkor is érvényes, ha a bíró újraindíthatja a válaszadót. | Ugyanez: a bíró bármely véges beszélgetést elkérheti, mégsem ismeri fel pontosan a nem kiszámítható válaszadókat. | Egyezik |
| 18(a) | Egy hipotézis pontosan akkor tesztelhető valamilyen módszerrel, ha alkalmas x-re x-relatívan effektíven is. | Ugyanez, mindhárom tesztelési fogalomra külön. | Egyezik |
| 18(b) | A nem kiszámíthatóságot orákulumos bíró sem igazolja határértékben. Az „x-ből nem kiszámítható” tulajdonságot semmilyen módszer sem. | Ugyanez. | Egyezik |
| 18(c) | Igen–nem válaszoknál {χ} pontosan akkor cáfolható biztosan, illetve igazolható határértékben x-relatívan, ha χ kiszámítható x-ből. A 9. tétel is átvihető olyan hipotézisekre, amelyekben nincs x-ből kiszámítható sorozat. | Ugyanez. | Egyezik |
| 18(d) | f-nek pontosan akkor van x-relatívan tesztelhető tanúformátuma, ha f x-ben hiperaritmetikus. Így alkalmas orákulummal minden f tanúsítható, Kleene O felismerése is. | Ugyanez. | Egyezik |
| 18(e) | Korlátlan válaszoknál (c) nem érvényes: a 13. állítás y\* viselkedése minden x-re biztosan cáfolható, pedig nem kiszámítható. | Ugyanez, y\*-ra megnevezve. | Egyezik |

### Elkülönített eszközök

| Pont | A cikk szerint | A formális állítás szerint | Ítélet |
| --- | --- | --- | --- |
| 19(c) | Ha minden kérdést megnyer legalább egy táblázat, akkor minden bemenethez van mindig nyerő lokális modell; a feltétel szükséges is. Ekkor van mindig nyerő, kiszámítható, de nem lokális modell is. | Az első mondat „pontosan akkor” alakban. A második ugyanez: a modell a teljes kérdést látja. | Egyezik |
| 19(d) | Ha legalább két kérdés van, a kitalálhatatlan bemenet nem kiszámítható, és a kitalálhatatlanság határértékben sem igazolható. | Ugyanez. | Egyezik |
| 19., valószínűségi változat | Független, azonos eloszlású, minden kérdést pozitív eséllyel adó sorsolásnál a bemenet 1 valószínűséggel kitalálhatatlan. Ekkor egyetlen kiszámítható lokális modell sem nyer mindig, utólag választva sem. Előre rögzített modell 1 valószínűséggel veszít. | Ugyanez, három tételben. | Egyezik |
| 20(a) | Ha z ν-sztochasztikus, és egy lokális modell nyerési arányának felső határértéke nagyobb c(G, ν)-nél, a modell nem kiszámítható. | Ugyanez. | Egyezik |
| 20(d) | Ha egyik kérdés valószínűsége sem 1, a ν-sztochasztikus bemenet nem kiszámítható, és ez a tulajdonság határértékben sem igazolható. | Ugyanez. | Egyezik |
| 20(e) | „A nyerési arány alsó határértéke nagyobb c-nél”: effektíven igazolható határértékben, de ott nem cáfolható, és biztosan sem nem igazolható, sem nem cáfolható. Felső határértékkel határértékben sem igazolható. | Ugyanez. A tagadó részekhez a Lean is felteszi, hogy egy forduló megnyerhető és elveszíthető. | Egyezik |

### Véletlen és a „gép” irány

| Pont | A cikk szerint | A formális állítás szerint | Ítélet |
| --- | --- | --- | --- |
| 21(c) | Van kiszámítható bíró, amelyre P\_ω = 1 pontosan akkor, ha ω nem kiszámítható. Általában H így pontosan akkor igazolható, ha megszámlálhatóan sok, határértékben igazolható hipotézis metszete. | Ugyanez. | Egyezik |
| 22(c) | Az, hogy a válaszadó x-ből kiszámítható, határértékben igazolható, de x-ből kiszámítható módszerrel nem. Az ellentettje sem igazolható így. | Ugyanez, egy tételben. | Egyezik |
| 22(d) | K pontosan akkor igazolható határértékben x-ből kiszámítható módszerrel, ha x magas fokú: x′ ≥\_T ∅″, vagyis x megállási problémájából kiszámítható a megállási probléma megállási problémája. Ilyen a megállási probléma. | Ugyanez. | Egyezik |
| 22(e) | Kiszámítható, véletlent használó bíróval K pontosan akkor igazolható p-megbízhatóan, ha p ≤ 1/2, és 1 valószínűséggel sem. ¬K viszont 1 valószínűséggel igazolható. | Ugyanez. | Egyezik |

## B. rész

### Fogalmak

| Fogalom | A cikk szerint | A specifikáció szerint | Ítélet |
| --- | --- | --- | --- |
| Bonyolultság, KC(x) (A.8, B.3) | Az x véges bitsorozatot egy rögzített univerzális gépen kiíró legrövidebb program hossza. Ez a gép minden más gépet legfeljebb állandóval hosszabb programmal utánoz. | Ugyanez egy konkrétan megadott regisztergépen. Két külön tétel mondja ki, hogy ez a gép minden regiszterprogramot utánoz, és hogy a hosszkülönbség csak a programtól függ. | Egyezik |
| Programok sorszáma és W (A.8, B.15) | φ₀, φ₁, … a parciálisan kiszámítható függvények szokásos felsorolása. W azoknak az e-knek a halmaza, amelyekre a φ\_e által kiszámított reláció jólrendezés. | A felsorolás a regiszterprogramok felsorolása. Jólrendezés: a reláció csak az alaphalmaz elemei között áll fenn, ott lineáris rendezés, és minden nem üres részhalmaznak van legkisebb eleme. | Egyezik |
| Kleene O (A.8) | A legszűkebb jelölésrendszer, amelyre az A.8. pont négy feltétele teljesül. | Az összes olyan rendszer közös része, amelyre ugyanez a négy feltétel teljesül. | Egyezik |
| Ugrás, x′ (A.8) | Azoknak a programoknak a halmaza, amelyek x ismeretében megállnak. | Ugyanez a regiszterprogramokra. A program x-nek mindig csak véges szeletét olvassa. | Egyezik |
| Π₁-mondat, Peano-aritmetika (A.8) | A Π₁-mondat alakja ∀x δ(x), ahol δ minden kvantora korlátos. A Peano-aritmetika a szokásos axiómákból és az indukcióból áll. | A korlátos rész előtt több „minden” kvantor is állhat, vagy egy sem. A Peano-aritmetika axiómái tételesen fel vannak sorolva, és ugyanazok. | Egyezik |
| Π⁰₁-osztály (A.5) | Van kiszámítható R, hogy ω ∈ C pontosan akkor, ha minden kezdőszeletére R teljesül. | Egy kiszámítható fa végtelen ágainak halmaza: ω pontosan akkor eleme, ha minden kezdőszelete a fában van. | Egyezik |

### Egyetlen válaszadó, hipotézisek és tanúk

| Pont | A cikk szerint | A specifikáció szerint | Ítélet |
| --- | --- | --- | --- |
| 3. tétel | Minden F formális rendszerhez van olyan c\_F, hogy F semmilyen konkrét, véges x-re nem bizonyítja: „KC(x) > c\_F”. Megfigyelt adatsorra sem. | Ugyanez, két tételben. F-ről csak annyit tesz fel, hogy ilyen alakú tételei géppel felsorolhatók és igazak. | Egyezik |
| 4. tétel | (a) Szabályos érmével generált sorozat 1 valószínűséggel nem kiszámítható. (b) Amit véletlent használó gép pozitív valószínűséggel előállít, az kiszámítható. (c) Nem kiszámítható f-re KK\_f nem igazolható biztosan, és véletlent használó gép 0 valószínűséggel valósítja meg. | Ugyanez. A (b) megfordítása is szerepel: minden kiszámítható sorozatot előállít ilyen gép pozitív valószínűséggel. | Egyezik |
| 5. tétel | Rögzített L nyelvben megszámlálható sok kivétellel minden p ∈ \[0, 1\] esetén a p torzítású érme törvénye nem írható le. | A leírható p-k halmaza megszámlálható. Egy formula akkor írja le a törvényt, ha egyedül arra igaz; a formulákat természetes számok jelölik. | Egyezik |
| 6. tétel | Minden μ törvényhez, n ≥ 1-hez és ε > 0-hoz van kiszámítható μ′, amely az első n megfigyelésen legfeljebb ε-nal tér el. Így minden ilyen esemény valószínűsége is legfeljebb ε-nal tér el. | Ugyanez, két tételben. | Egyezik |
| 8. lemma | Egy Π⁰₁-osztály izolált pontja kiszámítható. | Ugyanez, igen–nem sorozatokra. | Egyezik |
| 11. lemma | Az igaz Π₁-mondatok indexeinek halmaza nem eldönthető, a komplementere felsorolható. | Ugyanez. | Egyezik |
| 12. állítás | H1–H4 effektív tesztelhetőségét a 4. táblázat adja meg. H4 nem üres. | Mind a négy hipotézisre ugyanazok az igen–nem válaszok, mint a 4. táblázatban. Külön tétel, hogy H4 nem üres. | Egyezik |
| 13. állítás | H5 egyetlen eleme az a viselkedés, amely minden mondatra az igazságértékét, az igaz „létezik” mondatokra pedig a legkisebb tanút adja. H5 minden gépet kizár, és effektíven biztosan cáfolható. Az aritmetikai igazságnak tehát van ilyen tanúformátuma. | Ugyanez, négy külön tételben. H5 öt feltétele a B.13. pont öt feltétele. | Egyezik |
| 14. tétel | (a) Hiperaritmetikus f-nek van effektíven biztosan cáfolható tanúformátuma. (b) Nem hiperaritmetikus f-nek nincs olyan, amelyben H Σ¹₁-definiálható, effektíven biztosan cáfolható vagy határértékben igazolható. A jellemzés mindhárom formátumfajtára érvényes. | Ugyanez, négy tételben. | Egyezik |
| 15. következmény | W Π¹₁-teljes, így nem Σ¹₁ és nem hiperaritmetikus. A jólrendezések felismerésének ezért nincs effektíven biztosan cáfolható vagy határértékben igazolható tanúformátuma. Ugyanez áll Kleene O felismerésére. | Ugyanez, egy tétel W-re és egy O-ra. | Egyezik |

### Eszközök, véletlen és a „gép” irány

| Pont | A cikk szerint | A specifikáció szerint | Ítélet |
| --- | --- | --- | --- |
| 19(a), a GHZ eszközei | Kitalálhatatlan bemeneten a mindig nyerő három külön eszköz nem lehet mind gép. Mindegyik ismerheti az összes korábbi kérdést, a mostaniból csak a sajátját. | Ugyanez. | Egyezik |
| 19(e) | Az, hogy az eszközök minden fordulót megnyernek, effektíven biztosan cáfolható. | Ugyanez. A bíró a fordulók eredményeinek sorozatát látja: nyert vagy vesztett. | Egyezik |
| 20(b) | A 19(b) feltétele mellett, egyenletes ν-re: pontosan akkor lépi túl kiszámítható lokális modell a klasszikus értéket, ha z nem ν-sztochasztikus. Minden más ν-re van bemenet, amelyen ez nem teljesül. | Ugyanez, két tételben. | Egyezik |
| 20(c) | Független sorsolásnál a bemenet 1 valószínűséggel ν-sztochasztikus. Előre rögzített modell n forduló után legfeljebb exp(−ε²n/4) eséllyel haladja meg legalább ε-nal a klasszikus értéket (0 ≤ ε ≤ 2). | Ugyanez, két tételben. | Egyezik |
| 21(b) | ¬K pontosan akkor igazolható p-megbízhatóan, ha p ≤ 1/2. Ez az eset üres: ekkor egyetlen érmedobás, a válaszok figyelése nélkül, minden hipotézist igazol. | Ugyanez, két tételben. | Egyezik |
| 21(d), új szöveg | Legyen p > 1/2. Ha véletlent használó, kiszámítható bíró p megbízhatósággal igazol egy nem üres H-t, amelynek nincs kiszámítható eleme, akkor H kontinuum sok elemű; kisebb ilyen H-t tehát nem igazol. f-nek pontosan akkor van így igazolható tanúformátuma, ha hiperaritmetikus. Az 1 valószínűségű igazolásra ez nem áll: van olyan nem kiszámítható χ, amelyre {χ} így igazolható. | Ugyanez, négy tételben. | Egyezik |
| 21(e) | Emlékezet nélküli válaszadónál mindez kérdező bíróra is igaz: minden véletlent használó, kérdező bíróhoz van passzív bíró, amely pontosan ugyanazoknál a dobássorozatoknál állapodik meg az igennél. | Ugyanez, két tételben. A második szerint kiszámítható kérdező bíróhoz kiszámítható passzív bíró is van. | Egyezik |
| 22., az igaz mondatok sorozata | Az, hogy a válaszadó pontosan az igaz mondatokat állítja: effektíven cáfolható határértékben, de effektíven sem biztosan nem cáfolható, sem határértékben nem igazolható. Nem kiszámítható módszer biztosan cáfolja, és határértékben igazolja is. | Ugyanez, egyetlen tételben. | Egyezik |
