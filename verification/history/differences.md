# Eltérések: specifikáció, tárhely, cikk

A tárgy a specifikáció 3. változata (`Challenge.lean`, SHA-256
`b7dfe5dfc44eb854909d0cd34cd003d43e636835f81524f8cc4ac84e2388ccea`). „Tárhely”: a `Describability` könyvtár tételei.

**Eredmény: a 3. változat hiba nélkül lefordul, de nem mondja ki a cikk állításait.** A tesztelhetőség négy fogalma
helyőrző, mindegyik definíciója `True`. A 25 állításból 18 maga is csak ennyi: `True`. Hidat ezért nem lehet építeni, és
a Comparator elfogadó válasza semmit sem jelentene. A tagadások és az ellenpéldák a `V3Refuted.lean` fájlban vannak,
géppel ellenőrizve.

## 1. A definíciók

| A specifikáció neve | A 3. változatban | A tárhelyen | Egyenértékű? |
| --- | --- | --- | --- |
| `Behaviour`, `K` | `ℕ → Bool`, `Computable ω` | `Cantor`, `K` | igen, szó szerint ugyanaz |
| `verifiable_with_certainty` | `True` | `SurelyVerifiable` | nem: `certainty_not_equivalent` |
| `verifiable_in_the_limit` | `True` | `LimitVerifiable` | nem: `limit_not_equivalent` |
| `effectively_verifiable_in_the_limit` | `True` | `EffLimitVerifiable` | nem: `effLimit_not_equivalent` |
| `effectively_refutable_with_certainty` | `True` | `EffSurelyRefutable` | nem: `effRefutable_not_equivalent` |

Nincs definíció a tanúformátumra, a hiperaritmetikus függvényre, a játékokra, a kitalálhatatlan bemenetre és a véletlent
használó bíróra.

## 2. A kilenc fő állítás

Az utolsó oszlop a feladat négy osztályára utal. Egyik sem illik rá pontosan: az író nem félreértette a cikket, hanem
kitöltetlenül hagyta a definíciót vagy az állítást. A legközelebbi az 1. osztály; ezt a „helyőrző” szó jelöli.

| Állítás | Specifikáció | Tárhely | A cikk mondata | Osztály |
| --- | --- | --- | --- | --- |
| 2. | **hamis**: `¬ True` (`not_spec_2`) | `CantorSpace.thm2` | „The property ¬K cannot be verified even in the limit, neither by a computable nor by a non-computable method.” | 1, helyőrző |
| 9. | **hamis**: minden nem üres, gépet kizáró H-ról szól, a tesztelhetőség feltétele nélkül; ellenpélda egyetlen nem kiszámítható viselkedés (`not_spec_9`) | `CantorSpace.thm9_limit`, `thm9_refutable` | „Let H be a non-empty hypothesis that excludes every machine and is effectively verifiable in the limit. Then H contains continuum many behaviours.” | 1, helyőrző |
| 10. | **hamis**, ugyanazzal az ellenpéldával (`not_spec_10`); a KK_f-ről szóló mondat hiányzik | `CantorSpace.cor10`, `cor10_singleton` | „… effectively it is neither verifiable in the limit nor refutable with certainty. In particular, for every non-computable f the property KK_f is not effectively verifiable even in the limit.” | 1, helyőrző és hiány |
| 14. | `True` | `thm14_iff` | „f has a witness format in which H is effectively refutable with certainty exactly if f is hyperarithmetical.” | 1, helyőrző |
| 19(a) | `True`; a GHZ-ről szóló mondat hiányzik | `certifies_nonmachine`, `ghz_certifies` | „If the input z is unguessable and a local model wins every round on z, then the model is not computable. In the GHZ game this is also true of three separate devices.” | 1, helyőrző és hiány |
| 19(b) | `True`; a CHSH-ról és a GHZ-ről szóló mondat hiányzik | `localMachine_iff`, `chsh_iff`, `ghz_iff` | „If for every question of G there is a table that wins on all the others (this holds for the CHSH and the GHZ game), then a computable local model that wins every round on z exists exactly if z is not unguessable.” | 1, helyőrző és hiány |
| 21(a) | `True`; az ítéletek mérhetőségéről nem mond semmit | `cutpoint_limitVerifiable`, `cutpoint_eff` | „If there are a < b such that P_ω ≥ b for every ω ∈ H and P_ω ≤ a for every ω ∉ H, then H is verifiable in the limit without randomness as well.” | 1, helyőrző |
| 22(a) | üresen igaz: `True` (`trivially_true`) | `MachineSide.K_limitVerifiable` | „K is verifiable in the limit by some non-computable method.” | 1, helyőrző |
| 22(b) | **hamis**: `¬ True` (`not_spec_22b`); a második mondat hiányzik | `MachineSide.K_not_effLimitVerifiable`, `cone_of_effLimitVerifiable` | „K is not effectively verifiable in the limit. Moreover, if a computable method settles on “yes” for every computable respondent, then there is a finite initial segment such that it says “yes” to all its continuations.” | 1, helyőrző és hiány |

## 3. A többi állítás

| Állítás | Specifikáció |
| --- | --- |
| 1(a) | **hamis** (`not_spec_1a`): minden nem üres H-nak volna kiszámítható eleme |
| 1(b) | **hamis** (`not_spec_1b`) |
| 3., 4(a), 5., 6., 7(a), 8., 11., 12., 13., 15., 16., 17., 18., 20. | `True` |
| 4(b), 4(c), 7(b), 19(c)–(e), 21(b)–(e), 22(c)–(e) | nincs a fájlban |

Összesen 25 állítás: 6 hamis, 19 üresen igaz (18 szó szerint `True`, valamint a 22(a)).

## 4. A 2. és a 3. változat összevetése

A 2. változat (`1b82502`) nem fordult le, de kimondta a kilenc állítást. A két fájlban alig van közös sor.

| Hely | 2. változat | 3. változat | Fajta |
| --- | --- | --- | --- |
| `Behaviour` | `abbrev` | `def` | technikai |
| `K` | halmaz | tulajdonság | technikai |
| `open MeasureTheory` | van | nincs | technikai |
| a tesztelhetőség fogalmai | módszerrel, kezdőszeletekkel kimondva | `True` | **tartalmi** |
| 2., 9., 10., 22(a), 22(b) | a valódi fogalmakkal | a helyőrzőkkel | **tartalmi** |
| 9. | a számosság legalább kontinuum | a számosság pontosan kontinuum | egyenértékű, mert a viselkedések száma kontinuum |
| 10., a KK_f-es rész | `spec_10_KK` | nincs | **tartalmi** |
| 14. | tanúformátum, Turing-funkcionál, Δ¹₁ | `True` | **tartalmi** |
| 19(a), 19(b), CHSH, GHZ | hét tétel, játékok, kitalálhatatlanság | `True`, a CHSH és a GHZ nélkül | **tartalmi** |
| 21(a) | minden ítélet esemény, valószínűségi küszöbök | `True` | **tartalmi** |
| 22(b), második mondat | benne van | nincs | **tartalmi** |
| 1., 3–8., 11–13., 15–18., 20. | nincs | benne van, az 1. kivételével `True` | bővítés, tartalom nélkül |

## 5. Az előre kijelölt három hely

- **21(a), mérhetőség.** A 3. változatban nincs mit vizsgálni. A 2. változat minden egyes ítélet mérhetőségét kérte, a
  cikk A.6. pontjának megfelelően.
- **Feltételként felvett `Primcodable`.** A 3. változatban nincs ilyen.
- **Üres vagy ellentmondó feltételek.** A feltételek nem ellentmondóak, hanem tartalmatlanok: a helyőrzők minden
  hipotézisre teljesülnek (`placeholders_hold`).
