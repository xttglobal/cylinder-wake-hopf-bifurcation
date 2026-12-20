import Karman.TrialAngular
import Karman.StreamHyp
import Karman.Sha256

/-! # The stored jet trial streams satisfy `StreamHyp`

`notes/lean/trial-layer-spec.md`, Part B (items B1, B3, B4); the fields are defined in
`notes/lean/trial-stream-spec.md` §§1–5. B2 and the generic analysis are in `Karman.TrialAngular`.

* B1. Knots. `lean/tools/extract_knots.py` reads `bx` (537 radial knots) and `bt` (50 angular knots) from
  `../karmanhopf/runs/jetCu_00.npz` (archive SHA-256
  `9b2296e9fafb9abfc1e7f62fc5a804b000df4524a9b3e4eb045335bf6ff29280`; the eleven sibling archives carry the same
  vectors) and writes `Karman/data/trialKnots.hex`, SHA-256
  `3692f585c5c8cd2350406cfdcf8555bacf04f4a925a43d4ab712f3bd8c0e55e7`: 587 words of 16 hex digits, the exact
  integers `bx_i · 2^58` and `bt_j · 2^60` (every stored binary64 knot is such an integer). The literal lists
  `bxNum`, `btNum` below are guarded against that file at elaboration. Radial knots `bx i = bxNum[i] / 2^58`,
  `ξ_L = bx 536`; angular knots `θk j = bt j · π / fl(π)`, `fl(π) = bt 49` (spec §4), so `θk 49 = π`.
* B3. The index map of spec §3 (`dofNum`, `coefAt`: `Na = 3218` radial and `Ma = 296` angular dofs) and the
  stream `trialPsi x (ξ + iθ) = x₀ Ã(ξ) Σ_{j ≤ 49} B_{6j}(ρθ) + Σ_{2 ≤ a ≤ 3215, b ∉ {1, 295}} x(n a b) A_a(ξ) B_b(ρθ)`
  with `A_a = basisFn bx 536 a`, `B_b = basisFn θk 49 b`, `ρ` the triangle wave and `Ã` the wall value function
  extended by `1` for `ξ ≤ 0`. `trialPsi_cell`: on every cell it is spec §3's local formula
  `Σ_{α,β<8} c_{αβ} φ_α((ξ-ξ_i)/h_i; h_i) φ_β((ρθ-θ_j)/k_j; k_j)`, `c_{αβ} = coefAt x (d(i,α)) (d(j,β))`.
* B4. `trial_streamHyp x : StreamHyp (trialPsi x) (x 0) ξL` for every coefficient vector `x`.
-/

noncomputable section
namespace Karman.Wake.TrialStream
open Set Real
open Karman.Hermite1D Karman.TrialAngular

/-! ## B1. The knot tables -/

private def knotWords : String := include_str "data/trialKnots.hex"

private def digit (s : String) (i : ℕ) : ℕ :=
  if h : i < s.utf8ByteSize then
    let c := (s.getUTF8Byte ⟨i⟩ h).toNat
    if c ≤ 57 then c - 48 else c - 87
  else 0

private def readHex (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 16 * readHex i n + digit knotWords (i + n)

/-- `bx_i · 2^58`, `i = 0..536`: the radial knots of `jetCu_00.npz` (guarded below). -/
def bxNum : List ℕ :=
  [0, 7179898487072467, 14359796974144934, 21539695461217400, 28719593948289868, 35899492435362336,
  43079390922434808, 50259289409507272, 57439187896579736, 64619086383652200, 71798984870724664,
  78978883357797136, 86158781844869600, 93338680331942064, 100518578819014528, 107698477306086992,
  114878375793159456, 122058274280231920, 129238172767304384, 143597969741449296, 157957766715594240,
  172317563689739200, 186677360663884128, 201037157638029088, 215396954612174016, 229756751586318976,
  244116548560463936, 258476345534608864, 272836142508753824, 287195939482898720, 301555736457043712,
  315915533431188608, 330275330405333568, 344635127379478528, 358994924353623488, 373354721327768384,
  387714518301913344, 402074315276058304, 416434112250203264, 430793909224348160, 445153706198493184,
  459513503172638080, 473873300146783040, 488233097120927936, 502592894095072960, 516952691069217856,
  531312488043362816, 545672285017507712, 560032081991652736, 574391878965797568, 588751675939942400,
  603111472914087424, 617471269888232320, 631831066862377088, 646190863836521984, 660550660810666880,
  674910457784811776, 689270254758956672, 703630051733101568, 717989848707246336, 732349645681391360,
  746709442655536128, 761069239629681024, 775429036603825920, 789788833577970816, 804148630552115712,
  818508427526260608, 832868224500405376, 847228021474550272, 861587818448695296, 875947615422840064,
  890307412396984960, 904667209371129856, 919027006345274752, 933386803319419648, 947746600293564544,
  962106397267709312, 976466194241854336, 990825991215999232, 1005185788190144000, 1019545585164288896,
  1027443473500068608, 1035341361835848320, 1044029039005205888, 1052716716174563456, 1062273161060856832,
  1071829605947150208, 1082341695322072832, 1092853784696995584, 1104417083009410560, 1115980381321825408,
  1128700009465481984, 1141419637609138432, 1155411228567160832, 1169402819525182976, 1178976017507946240,
  1188549215490709248, 1198122413473472512, 1207695611456235776, 1217268809438999296, 1226842007421762560,
  1236415205404525824, 1245988403387289088, 1255561601370052352, 1265134799352815616, 1274707997335578624,
  1284281195318341888, 1291461093805414400, 1298640992292486656, 1305820890779559168, 1313000789266631680,
  1320180687753704192, 1327360586240776704, 1334540484727848960, 1341720383214921472, 1348900281701993984,
  1356080180189066240, 1363260078676138752, 1370439977163211264, 1376183895952869120, 1381927814742527232,
  1387671733532185088, 1393415652321843200, 1399159571111501056, 1404903489901158912, 1410647408690817024,
  1416391327480474880, 1422135246270132992, 1427879165059790848, 1432665764051172352, 1437452363042554112,
  1442238962033935616, 1447025561025317120, 1451812160016698880, 1456598759008080384, 1461385357999462144,
  1466171956990843648, 1470958555982225408, 1475745154973607168, 1480531753964988672, 1485318352956370432,
  1489421152091840512, 1493523951227310336, 1497626750362780416, 1501729549498250240, 1505832348633720320,
  1509935147769190144, 1514037946904660224, 1518140746040130048, 1522243545175600128, 1526346344311069952,
  1530449143446540032, 1534551942582009856, 1538654741717479936, 1542757540852949760, 1546347490096485888,
  1549937439340022272, 1553527388583558400, 1557117337827094528, 1560707287070630912, 1564297236314167040,
  1567887185557703424, 1571477134801239552, 1574668200795493888, 1577859266789748480, 1581050332784002816,
  1584241398778257408, 1587432464772511744, 1590623530766766336, 1593814596761020672, 1597005662755275264,
  1600196728749529600, 1603068688144358656, 1605940647539187456, 1608812606934016512, 1611684566328845312,
  1614556525723674368, 1617428485118503424, 1620300444513332224, 1623172403908161280, 1626044363302990080,
  1628916322697819136, 1631527194874936320, 1634138067052053760, 1636748939229170944, 1639359811406288128,
  1641970683583405312, 1644581555760522752, 1647192427937639936, 1649803300114757120, 1652414172291874304,
  1655025044468991744, 1657635916646108928, 1660826982640363264, 1664018048634617856, 1667209114628872192,
  1670400180623126528, 1673591246617381120, 1676782312611635456, 1679973378605889792, 1683164444600144384,
  1686355510594398720, 1689227469989227776, 1692099429384056576, 1694971388778885632, 1697843348173714432,
  1700715307568543488, 1703587266963372544, 1706459226358201344, 1709331185753030400, 1712203145147859200,
  1715075104542688256, 1717685976719805440, 1720296848896922880, 1722907721074040064, 1725518593251157248,
  1728129465428274688, 1730740337605391872, 1733351209782509312, 1735962081959626496, 1738572954136743680,
  1741183826313861120, 1743794698490978304, 1746187997986669056, 1748581297482359808, 1750974596978050816,
  1753367896473741568, 1755761195969432320, 1758154495465123328, 1760547794960814080, 1762941094456504832,
  1765334393952195584, 1767727693447886336, 1770120992943577344, 1772514292439268096, 1774723491973751808,
  1776932691508235776, 1779141891042719488, 1781351090577203456, 1783560290111687168, 1785769489646170880,
  1787978689180654848, 1790187888715138560, 1792397088249622272, 1794606287784106240, 1796815487318589952,
  1799024686853073920, 1801233886387557632, 1803285285955292672, 1805336685523027712, 1807388085090762496,
  1809439484658497536, 1811490884226232576, 1813542283793967616, 1815593683361702400, 1817645082929437440,
  1819696482497172480, 1821747882064907520, 1823799281632642560, 1825850681200377344, 1827902080768112384,
  1829953480335847424, 1831868119932400128, 1833782759528952832, 1835697399125505536, 1837612038722057984,
  1839526678318610688, 1841441317915163392, 1843355957511716096, 1845270597108268800, 1847185236704821504,
  1849099876301374208, 1851014515897926912, 1852929155494479360, 1854843795091032064, 1856758434687584768,
  1858673074284137472, 1860882273818621184, 1863091473353105152, 1865300672887588864, 1867509872422072832,
  1869719071956556544, 1871928271491040256, 1874137471025524224, 1876346670560007936, 1878555870094491648,
  1880765069628975616, 1882974269163459328, 1885183468697943296, 1887392668232427008, 1889307307828979712,
  1891221947425532416, 1893136587022084864, 1895051226618637568, 1896965866215190272, 1898880505811742976,
  1900795145408295680, 1902709785004848128, 1904624424601400832, 1906539064197953536, 1908453703794506240,
  1910368343391058944, 1912282982987611392, 1914197622584164096, 1916112262180716800, 1917907236802484992,
  1919702211424252928, 1921497186046021120, 1923292160667789312, 1925087135289557248, 1926882109911325440,
  1928677084533093632, 1930472059154861568, 1932267033776629760, 1934062008398397952, 1935856983020166144,
  1937651957641934080, 1939446932263702272, 1941241906885470464, 1943036881507238400, 1944831856129006592,
  1946427389126133760, 1948022922123260928, 1949618455120388096, 1951213988117515264, 1952809521114642688,
  1954405054111769856, 1956000587108897024, 1957596120106024192, 1959191653103151360, 1960787186100278528,
  1962382719097405696, 1963978252094532864, 1965573785091660032, 1967169318088787456, 1968764851085914624,
  1970360384083041792, 1971955917080168960, 1973551450077296128, 1974987429774710528, 1976423409472125184,
  1977859389169539584, 1979295368866954240, 1980731348564368640, 1982167328261783040, 1983603307959197696,
  1985039287656612096, 1986475267354026752, 1987911247051441152, 1989347226748855552, 1990783206446270208,
  1992219186143684608, 1993655165841099264, 1995091145538513664, 1996527125235928064, 1997963104933342720,
  1999399084630757120, 2000835064328171776, 2002271044025586176, 2003576480114144768, 2004881916202703360,
  2006187352291261952, 2007492788379820800, 2008798224468379392, 2010103660556937984, 2011409096645496576,
  2012714532734055168, 2014019968822613760, 2015325404911172352, 2016630840999731200, 2017936277088289792,
  2019241713176848384, 2020547149265406976, 2021852585353965568, 2023158021442524160, 2024463457531082752,
  2025768893619641344, 2027074329708200192, 2028379765796758784, 2029685201885317376, 2030990637973875968,
  2032187287721721344, 2033383937469566720, 2034580587217412096, 2035777236965257472, 2036973886713102848,
  2038170536460948480, 2039367186208793856, 2040563835956639232, 2041760485704484608, 2042957135452329984,
  2044153785200175360, 2045350434948020736, 2046547084695866112, 2047743734443711488, 2048940384191556864,
  2050137033939402240, 2051333683687247616, 2052530333435092992, 2053726983182938624, 2054923632930784000,
  2056120282678629376, 2057316932426474752, 2058513582174320128, 2059710231922165504, 2060906881670010880,
  2062103531417856256, 2063300181165701632, 2064496830913547264, 2065693480661392640, 2066890130409238016,
  2068086780157083392, 2069283429904928768, 2070480079652774144, 2071676729400619520, 2072873379148464896,
  2074070028896310272, 2075266678644155904, 2076463328392001280, 2077659978139846656, 2078856627887692032,
  2080053277635537408, 2081249927383382784, 2082446577131228160, 2083643226879073792, 2084839876626919168,
  2086036526374764544, 2087233176122609920, 2088429825870455296, 2089534425637697280, 2090639025404939264,
  2091743625172180992, 2092848224939422976, 2093952824706664960, 2095057424473906944, 2096162024241148672,
  2097266624008390656, 2098371223775632640, 2099475823542874624, 2100580423310116352, 2101685023077358336,
  2102789622844600320, 2103894222611842304, 2104998822379084288, 2106103422146326016, 2107208021913568000,
  2108312621680809984, 2109417221448051968, 2110521821215293696, 2111626420982535680, 2112731020749777664,
  2113835620517019648, 2114940220284261376, 2116044820051503360, 2117149419818745344, 2118139750644548352,
  2119130081470351616, 2120120412296154624, 2121110743121957632, 2122101073947760896, 2123091404773563904,
  2124081735599366912, 2125072066425169920, 2126062397250973184, 2127052728076776192, 2128043058902579200,
  2129033389728382464, 2130023720554185472, 2131014051379988480, 2132004382205791744, 2132994713031594752,
  2133985043857397760, 2134975374683201024, 2135965705509004032, 2136956036334807040, 2137946367160610304,
  2138936697986413312, 2139927028812216320, 2140917359638019328, 2141907690463822592, 2142898021289625600,
  2143888352115428608, 2144878682941231872, 2145869013767034880, 2174588607715324672, 2203308201663614464,
  2232027795611904256, 2260747389560193792, 2289466983508483840, 2318186577456773632, 2346906171405063168,
  2375625765353353216, 2404345359301642752, 2433064953249932288, 2461784547198222336, 2490504141146511872,
  2519223735094801920, 2547943329043091968, 2576662922991381504, 2605382516939671040, 2634102110887960576,
  2662821704836250624, 2691541298784540672, 2720260892732830208, 2748980486681120256, 2770695301617632256,
  2792410116554143744, 2814124931490655744, 2835839746427167232, 2857554561363679232, 2879269376300190720,
  2900984191236702720, 2922699006173214208, 2944413821109726208, 2966128636046237696, 2987843450982749696,
  3009558265919261696, 3031273080855773184, 3052987895792284672, 3074702710728796672, 3096417525665308672,
  3118132340601820160, 3139847155538332160, 3161561970474843648, 3183276785411355648, 3204991600347867136,
  3226706415284379136, 3248421230220890624, 3270136045157402624, 3291850860093914112, 3313565675030426112,
  3335280489966938112, 3356995304903449600, 3378710119839961600, 3400424934776473088, 3422139749712985088,
  3443854564649496576]

/-- `bt_j · 2^60`, `j = 0..49`: the angular knots of `jetCu_00.npz` (guarded below). -/
def btNum : List ℕ :=
  [0, 5188146770730811, 11673330234144324, 19779809563411216, 29912908724994832, 42579282676974352,
  58412250116948752, 78203459416916752, 102942471041876752, 133866235573076752, 172520941237076736,
  220839323317076736, 281237300917076736, 356734772917076736, 451106612917076736, 569071412917076736,
  699801249927835008, 830531086938593280, 961260923949351552, 1091990760960109824, 1222720597970868224,
  1353450434981626368, 1484180271992384512, 1614910109003142912, 1745639946013901056, 1876369783024659456,
  2007099620035417856, 2137829457046176000, 2268559294056934144, 2399289131067692544, 2530018968078450688,
  2660748805089209344, 2791478642099966976, 2922208479110725632, 3052938316121484288, 3170903116121484288,
  3265274956121484288, 3340772428121484288, 3401170405721484288, 3449488787801484288, 3488143493465484288,
  3519067257996684288, 3543806269621644288, 3563597478921612288, 3579430446361586688, 3592096820313566208,
  3602229919475149824, 3610336398804417024, 3616821582267830272, 3622009729038561280]

#guard Karman.Sha256.hex knotWords.toUTF8 =
  "3692f585c5c8cd2350406cfdcf8555bacf04f4a925a43d4ab712f3bd8c0e55e7"
#guard knotWords.utf8ByteSize == 587 * 17 && bxNum.length == 537 && btNum.length == 50
#guard (List.range 537).all fun i => bxNum.getD i 0 == readHex (17 * i) 16
#guard (List.range 50).all fun i => btNum.getD i 0 == readHex (17 * (537 + i)) 16
-- Must fail: a changed knot is detected.
#guard !((List.range 537).all fun i =>
  (bxNum.set 300 (bxNum.getD 300 0 + 1)).getD i 0 == readHex (17 * i) 16)

/-- Strictly increasing, checked on adjacent pairs. -/
def incr : List ℕ → Bool
  | a :: b :: l => decide (a < b) && incr (b :: l)
  | _ => true

theorem incr_getD : ∀ (l : List ℕ), incr l = true → ∀ j, j + 1 < l.length →
    l.getD j 0 < l.getD (j + 1) 0
  | a :: b :: l, h, 0, _ => by
      simp only [incr, Bool.and_eq_true, decide_eq_true_eq] at h
      simpa using h.1
  | a :: b :: l, h, j + 1, hj => by
      simp only [incr, Bool.and_eq_true] at h
      have := incr_getD (b :: l) h.2 j (by simp only [List.length_cons] at hj ⊢; omega)
      simpa using this
  | [_], _, _, hj => by simp only [List.length_cons, List.length_nil] at hj; omega
  | [], _, _, hj => by simp only [List.length_nil] at hj; omega

set_option profiler true in
theorem bxNum_incr : incr bxNum = true := by decide +kernel
theorem btNum_incr : incr btNum = true := by decide +kernel
theorem bxNum_length : bxNum.length = 537 := by decide +kernel
theorem btNum_length : btNum.length = 50 := by decide +kernel
theorem bxNum_zero : bxNum.getD 0 0 = 0 := by decide +kernel
theorem btNum_zero : btNum.getD 0 0 = 0 := by decide +kernel

-- Control: the check rejects a non-increasing list.
example : incr [0, 2, 2] = false := by decide

/-- Radial knots `ξ_i = bx i` (exact binary64 dyadics). -/
@[irreducible] def bx (i : ℕ) : ℝ := (bxNum.getD i 0 : ℝ) / 2 ^ 58

/-- Stored angular knots `bt j` (exact binary64 dyadics; `bt 49 = fl(π)`). -/
@[irreducible] def bt (j : ℕ) : ℝ := (btNum.getD j 0 : ℝ) / 2 ^ 60

theorem bx_strict : ∀ j < 536, bx j < bx (j + 1) := by
  intro j hj
  rw [bx, bx]
  have := incr_getD bxNum bxNum_incr j (by rw [bxNum_length]; omega)
  exact div_lt_div_of_pos_right (by exact_mod_cast this) (by positivity)

theorem bt_strict : ∀ j < 49, bt j < bt (j + 1) := by
  intro j hj
  rw [bt, bt]
  have := incr_getD btNum btNum_incr j (by rw [btNum_length]; omega)
  exact div_lt_div_of_pos_right (by exact_mod_cast this) (by positivity)

theorem bx_zero : bx 0 = 0 := by rw [bx, bxNum_zero]; simp

theorem bt_zero : bt 0 = 0 := by rw [bt, btNum_zero]; simp

/-- The outer end `ξ_L = bx 536 = 11.948270722294737`. -/
def ξL : ℝ := bx 536

/-- `fl(π)`, the stored last angular knot. -/
def flPi : ℝ := bt 49

theorem flPi_pos : 0 < flPi := by
  have h := t_mono bt_strict (show 1 ≤ 49 by norm_num) le_rfl
  have h0 := bt_strict 0 (by norm_num)
  rw [bt_zero] at h0
  exact lt_of_lt_of_le h0 h

/-- Angular knots `θ_j = bt_j · π / fl(π)` (spec §4). -/
def θk (j : ℕ) : ℝ := bt j * π / flPi

theorem θk_strict : ∀ j < 49, θk j < θk (j + 1) := fun j hj =>
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (bt_strict j hj) pi_pos) flPi_pos

theorem θk_zero : θk 0 = 0 := by simp [θk, bt_zero]

theorem θk_last : θk 49 = π := by
  rw [θk, show bt 49 = flPi from rfl]; exact mul_div_cancel_left₀ π flPi_pos.ne'

/-! ## Generic facts on a knot vector: dof cases, vanishing, regularity -/

section Generic
variable {t : ℕ → ℝ} {n : ℕ}

theorem basis_cases (n a : ℕ) :
    (∃ q, a = 6 * q ∧ basisFn t n a = valFn t n q) ∨
    (∃ q, a = 6 * q + 1 ∧ basisFn t n a = slopeFn t n q) ∨
    ∃ q m, m < 4 ∧ a = 6 * q + (m + 2) ∧ basisFn t n a = bubFn t q m := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 6 ∧ a = 6 * q + r :=
    ⟨a / 6, a % 6, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod a 6).symm⟩
  interval_cases r
  · exact Or.inl ⟨q, rfl, basisFn_val n q⟩
  · exact Or.inr (Or.inl ⟨q, rfl, basisFn_slope n q⟩)
  · exact Or.inr (Or.inr ⟨q, 0, by norm_num, rfl, basisFn_bub n q 0 (by norm_num)⟩)
  · exact Or.inr (Or.inr ⟨q, 1, by norm_num, rfl, basisFn_bub n q 1 (by norm_num)⟩)
  · exact Or.inr (Or.inr ⟨q, 2, by norm_num, rfl, basisFn_bub n q 2 (by norm_num)⟩)
  · exact Or.inr (Or.inr ⟨q, 3, by norm_num, rfl, basisFn_bub n q 3 (by norm_num)⟩)

variable (ht : ∀ j < n, t j < t (j + 1)) (hn : 0 < n)
include ht hn

/-- A basis function other than the value function of knot `k` vanishes at knot `k`. -/
theorem basis_at_knot {a k : ℕ} (ha : a < 6 * n + 2) (hk : k ≤ n) (hak : a ≠ 6 * k) :
    basisFn t n a (t k) = 0 := by
  rcases basis_cases n a with ⟨q, rfl, e⟩ | ⟨q, rfl, e⟩ | ⟨q, m, hm, rfl, e⟩ <;> rw [e]
  · rw [(valFn_at_knot (i := q) ht hn (by omega) hk).1]; exact if_neg (by omega)
  · exact (slopeFn_at_knot ht hn (by omega) hk).1
  · exact (bub_at_knot hm ht (by omega) hk).1

/-- Vanishing to the left of knot `k` when the support starts at or after knot `k`. -/
theorem basis_zero_left {a k : ℕ} (ha : a < 6 * n + 2) (hk : k ≤ n) (hak : 6 * k + 2 ≤ a) {x : ℝ}
    (hx : x ≤ t k) : basisFn t n a x = 0 := by
  rcases hx.lt_or_eq with hx | hx
  · rcases basis_cases n a with ⟨q, rfl, e⟩ | ⟨q, rfl, e⟩ | ⟨q, m, hm, rfl, e⟩ <;> rw [e]
    · exact knotGen_support (cellFn t) ht hn (by omega)
        (Or.inl (hx.trans_le (t_mono ht (by omega) (by omega))))
    · exact knotGen_support (cellFn t) ht hn (by omega)
        (Or.inl (hx.trans_le (t_mono ht (by omega) (by omega))))
    · exact (bub_support (ht q (by omega)).le (Or.inl (hx.trans_le (t_mono ht (by omega) (by omega))))).1
  · rw [hx]; exact basis_at_knot ht hn ha hk (by omega)

/-- Vanishing to the right of knot `k` when the support ends at or before knot `k`. -/
theorem basis_zero_right {a k : ℕ} (hk : k ≤ n) (hak : a < 6 * k) {x : ℝ} (hx : t k ≤ x) :
    basisFn t n a x = 0 := by
  rcases hx.lt_or_eq with hx | hx
  · rcases basis_cases n a with ⟨q, rfl, e⟩ | ⟨q, rfl, e⟩ | ⟨q, m, hm, rfl, e⟩ <;> rw [e]
    · exact knotGen_support (cellFn t) ht hn (by omega)
        (Or.inr ((t_mono ht (by omega) hk).trans_lt hx))
    · exact knotGen_support (cellFn t) ht hn (by omega)
        (Or.inr ((t_mono ht (by omega) hk).trans_lt hx))
    · exact (bub_support (ht q (by omega)).le (Or.inr ((t_mono ht (by omega) hk).trans_lt hx))).1
  · rw [← hx]; exact basis_at_knot ht hn (by omega) hk (by omega)

/-- Off the eight local dofs of cell `i`, a basis function vanishes on cell `i`. -/
theorem basis_off_cell {a i : ℕ} (ha : a < 6 * n + 2) (hi : i < n) (hoff : a < 6 * i ∨ 6 * i + 8 ≤ a)
    {x : ℝ} (hx : x ∈ Icc (t i) (t (i + 1))) : basisFn t n a x = 0 := by
  rcases hoff with h | h
  · exact basis_zero_right ht hn hi.le h hx.1
  · exact basis_zero_left ht hn ha (by omega) (by omega) hx.2

/-- Inner radial functions (`2 ≤ a < 6n`: not the dofs of the end knots) are `Good1`. -/
theorem basis_good1 {a : ℕ} (h2 : 2 ≤ a) (ha : a < 6 * n) : Good1 (basisFn t n a) := by
  rcases basis_cases n a with ⟨q, rfl, e⟩ | ⟨q, rfl, e⟩ | ⟨q, m, hm, rfl, e⟩ <;> rw [e]
  · exact good1_of_support ((cellLip_nonneg t _ _).trans (le_max_left _ _))
      (knot_mid_hasDerivAt pair_val ht (by omega) (by omega))
      (knot_mid_lip pair_val ht (by omega) (by omega)) (t (q - 1)) (t (min (q + 1) n))
      (fun x hx => knotGen_support _ ht hn (by omega) hx)
      (fun x hx => knotGen_support _ ht hn (by omega) hx)
  · exact good1_of_support ((cellLip_nonneg t _ _).trans (le_max_left _ _))
      (knot_mid_hasDerivAt pair_slope ht (by omega) (by omega))
      (knot_mid_lip pair_slope ht (by omega) (by omega)) (t (q - 1)) (t (min (q + 1) n))
      (fun x hx => knotGen_support _ ht hn (by omega) hx)
      (fun x hx => knotGen_support _ ht hn (by omega) hx)
  · exact good1_of_support (cellLip_nonneg t _ _) (bub_hasDerivAt hm ht (by omega))
      (bub_lip hm ht (by omega)) (t q) (t (q + 1))
      (fun x hx => (bub_support (ht q (by omega)).le hx).1)
      (fun x hx => (bub_support (ht q (by omega)).le hx).2)

/-- Every angular basis function the stream uses (`b ≠ 1`, `b ≠ 6n+1`: the axis slope dofs are
constrained) satisfies the hypotheses of B2 on `[t 0, t n]`. -/
theorem basis_fold_input {b : ℕ} (hb : b < 6 * n + 2) (h1 : b ≠ 1) (h2 : b ≠ 6 * n + 1) :
    ∃ g' : ℝ → ℝ, ∃ K : ℝ, 0 ≤ K ∧
      (∀ y ∈ Icc (t 0) (t n), HasDerivWithinAt (basisFn t n b) (g' y) (Icc (t 0) (t n)) y) ∧
      g' (t 0) = 0 ∧ g' (t n) = 0 ∧ LipOn K g' (Icc (t 0) (t n)) := by
  rcases basis_cases n b with ⟨q, rfl, e⟩ | ⟨q, rfl, e⟩ | ⟨q, m, hm, rfl, e⟩ <;> rw [e]
  · refine ⟨valFnD t n q, ?_⟩
    have z0 := (valFn_at_knot ht hn (show q ≤ n by omega) (Nat.zero_le n)).2
    have zn := (valFn_at_knot ht hn (show q ≤ n by omega) le_rfl).2
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · exact ⟨_, cellLip_nonneg t 0 0,
        fun y hy => (knot_zero_hasDerivWithinAt pair_val ht hn hy.1).mono Icc_subset_Ici_self, z0, zn,
        (knot_zero_lip pair_val ht hn).mono_set Icc_subset_Ici_self⟩
    rcases (show q = n ∨ q < n by omega) with rfl | hqn
    · exact ⟨_, cellLip_nonneg t _ 2,
        fun y hy => (knot_last_hasDerivWithinAt pair_val ht hn hy.2).mono Icc_subset_Iic_self, z0, zn,
        (knot_last_lip pair_val ht hn).mono_set Icc_subset_Iic_self⟩
    · exact ⟨_, (cellLip_nonneg t _ _).trans (le_max_left _ _),
        fun y _ => (knot_mid_hasDerivAt pair_val ht hq0 hqn y).hasDerivWithinAt, z0, zn,
        fun x _ y _ => knot_mid_lip pair_val ht hq0 hqn x y⟩
  · have hq0 : 0 < q := by omega
    have hqn : q < n := by omega
    have z0 := (slopeFn_at_knot ht hn hqn.le (Nat.zero_le n)).2
    have zn := (slopeFn_at_knot ht hn hqn.le le_rfl).2
    simp only [show (0 : ℕ) ≠ q by omega, show n ≠ q by omega, ↓reduceIte] at z0 zn
    exact ⟨slopeFnD t n q, _, (cellLip_nonneg t _ _).trans (le_max_left _ _),
      fun y _ => (knot_mid_hasDerivAt pair_slope ht hq0 hqn y).hasDerivWithinAt, z0, zn,
      fun x _ y _ => knot_mid_lip pair_slope ht hq0 hqn x y⟩
  · have hqn : q < n := by omega
    exact ⟨bubFnD t q m, _, cellLip_nonneg t q (m + 4),
      fun y _ => (bub_hasDerivAt hm ht hqn y).hasDerivWithinAt,
      (bub_at_knot hm ht hqn (Nat.zero_le n)).2, (bub_at_knot hm ht hqn le_rfl).2,
      fun x _ y _ => bub_lip hm ht hqn x y⟩

omit ht in
/-- Every point of `[t 0, t n]` lies in a cell. -/
theorem exists_cell {y : ℝ} (hy : y ∈ Icc (t 0) (t n)) : ∃ i < n, y ∈ Icc (t i) (t (i + 1)) := by
  suffices H : ∀ m, 1 ≤ m → m ≤ n → y ≤ t m → ∃ i < m, y ∈ Icc (t i) (t (i + 1)) by
    obtain ⟨i, hi, h⟩ := H n hn le_rfl hy.2
    exact ⟨i, hi, h⟩
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro _ hmn hym
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨0, by norm_num, hy.1, hym⟩
    by_cases h : y ≤ t m
    · obtain ⟨i, hi, hc⟩ := ih hm (by omega) h
      exact ⟨i, by omega, hc⟩
    · exact ⟨m, by omega, (not_le.mp h).le, hym⟩

/-- Partition of unity: the value functions sum to `1` on `[t 0, t n]`. -/
theorem sum_val_eq_one {y : ℝ} (hy : y ∈ Icc (t 0) (t n)) :
    ∑ j ∈ Finset.range (n + 1), basisFn t n (6 * j) y = 1 := by
  obtain ⟨i, hi, hc⟩ := exists_cell hn hy
  rw [Finset.sum_eq_add i (i + 1) (by omega)]
  · have e0 : 6 * i = localDof i 0 := by simp only [localDof, localOff]; ring
    have e2 : 6 * (i + 1) = localDof i 2 := by simp only [localDof, localOff]; ring
    rw [e0, e2, basisFn_localDof (α := 0) ht hi (by norm_num) hc,
      basisFn_localDof (α := 2) ht hi (by norm_num) hc, shapeH, shapeH, (mult_table _).1,
      (mult_table _).2.2.1]
    simp only [shape, phi0, phi2]
    ring
  · intro j hj hne
    have hj' : j < n + 1 := Finset.mem_range.1 hj
    exact basis_off_cell ht hn (by omega) hi (by omega) hc
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

omit ht hn in
/-- Reindexing a sum over all dofs to the eight local dofs of cell `i`. -/
theorem sum_local {M : Type*} [AddCommMonoid M] (f : ℕ → M) {N i : ℕ} (hN : 6 * i + 8 ≤ N)
    (hz : ∀ a < N, (a < 6 * i ∨ 6 * i + 8 ≤ a) → f a = 0) :
    ∑ a ∈ Finset.range N, f a = ∑ α ∈ Finset.range 8, f (localDof i α) := by
  have h1 : ∑ a ∈ Finset.range N, f a = ∑ a ∈ Finset.Ico (6 * i) (6 * i + 8), f a := by
    symm
    refine Finset.sum_subset (fun a ha => ?_) (fun a ha hna => ?_)
    · simp only [Finset.mem_Ico, Finset.mem_range] at ha ⊢; omega
    · simp only [Finset.mem_Ico, Finset.mem_range, not_and_or, not_le, not_lt] at ha hna
      exact hz a ha (by omega)
  rw [h1, Finset.sum_Ico_eq_sum_range, show 6 * i + 8 - 6 * i = 8 by omega]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, localDof, localOff]
  abel

end Generic

theorem sum_mod6 {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ b ∈ Finset.range (6 * m + 2), (if b % 6 = 0 then f b else 0) =
      ∑ j ∈ Finset.range (m + 1), f (6 * j) := by
  induction m with
  | zero => simp [Finset.sum_range_succ]
  | succ m ih =>
    have e2 : ¬ (6 * m + 2) % 6 = 0 := by omega
    have e3 : ¬ (6 * m + 2 + 1) % 6 = 0 := by omega
    have e4 : ¬ (6 * m + 2 + 1 + 1) % 6 = 0 := by omega
    have e5 : ¬ (6 * m + 2 + 1 + 1 + 1) % 6 = 0 := by omega
    have e6 : (6 * m + 2 + 1 + 1 + 1 + 1) % 6 = 0 := by omega
    have e7 : ¬ (6 * m + 2 + 1 + 1 + 1 + 1 + 1) % 6 = 0 := by omega
    rw [show 6 * (m + 1) + 2 = 6 * m + 2 + 1 + 1 + 1 + 1 + 1 + 1 by ring,
      Finset.sum_range_succ _ (6 * m + 2 + 1 + 1 + 1 + 1 + 1),
      Finset.sum_range_succ _ (6 * m + 2 + 1 + 1 + 1 + 1), Finset.sum_range_succ _ (6 * m + 2 + 1 + 1 + 1),
      Finset.sum_range_succ _ (6 * m + 2 + 1 + 1), Finset.sum_range_succ _ (6 * m + 2 + 1),
      Finset.sum_range_succ _ (6 * m + 2), ih, if_neg e2, if_neg e3, if_neg e4, if_neg e5, if_pos e6, if_neg e7,
      Finset.sum_range_succ (n := m + 1), show 6 * m + 2 + 1 + 1 + 1 + 1 = 6 * (m + 1) by ring]
    simp only [add_zero]

/-! ## The wall function `Ã`: the value function of knot `0`, extended by `1` for `ξ ≤ t 0` -/

section Wall
variable (t : ℕ → ℝ)

def wallFn : ℝ → ℝ := step (t 0) (fun _ => 1) (step (t (0 + 1)) (cellFn t 0 0) (fun _ => 0))
def wallFnD : ℝ → ℝ := step (t 0) (fun _ => 0) (step (t (0 + 1)) (cellFnD t 0 0) (fun _ => 0))

variable {t} (h01 : t 0 < t (0 + 1))
include h01

theorem wall_conds : cellFn t 0 0 (t 0) = 1 ∧ cellFnD t 0 0 (t 0) = 0 ∧
    cellFn t 0 0 (t (0 + 1)) = 0 ∧ cellFnD t 0 0 (t (0 + 1)) = 0 := by
  obtain ⟨⟨a0, a1, a2, a3⟩, -⟩ := coef_table
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cellFn_left, a0, (mult_table _).1, mul_one]
  · rw [cellFnD_left, a1, mul_zero]
  · rw [cellFn_right t 0 h01, a2, mul_zero]
  · rw [cellFnD_right t 0 h01, a3, mul_zero]

theorem wall_hasDerivAt (x : ℝ) : HasDerivAt (wallFn t) (wallFnD t x) x := by
  obtain ⟨c0, c0', c1, c1'⟩ := wall_conds h01
  have hz : ∀ x, HasDerivAt (fun _ : ℝ => (0 : ℝ)) ((fun _ : ℝ => (0 : ℝ)) x) x :=
    fun x => hasDerivAt_const x 0
  have h1 : ∀ x, HasDerivAt (fun _ : ℝ => (1 : ℝ)) ((fun _ : ℝ => (0 : ℝ)) x) x :=
    fun x => hasDerivAt_const x 1
  have inner := step_hasDerivAt (c := t (0 + 1)) (cellFn_hasDerivAt t 0 0) hz c1 c1'
  exact step_hasDerivAt (c := t 0) h1 inner (by simp [step, h01.le, c0]) (by simp [step, h01.le, c0']) x

theorem wallFnD_eq : wallFnD t = twoCell (t 0) (t 0) (t (0 + 1)) (cellFnD t 0 0) (cellFnD t 0 0) := by
  obtain ⟨-, c0', -, -⟩ := wall_conds h01
  funext x
  rcases lt_trichotomy x (t 0) with h | h | h
  · simp [wallFnD, step, twoCell_apply, h, h.le]
  · rw [h]; simp [wallFnD, step, twoCell_apply, c0']
  · simp [wallFnD, step, twoCell_apply, not_lt.mpr h.le, not_le.mpr h]

theorem wall_lip (x y : ℝ) : |wallFnD t x - wallFnD t y| ≤ cellLip t 0 0 * |x - y| := by
  obtain ⟨-, c0', -, c1'⟩ := wall_conds h01
  rw [wallFnD_eq h01]
  have L := cellFnD_lip t 0 h01
  exact twoCell_lip_univ (cellLip_nonneg t 0 0) le_rfl h01.le
    (L.mono_set (Icc_subset_Icc le_rfl h01.le)) L c0' rfl c1' x (mem_univ _) y (mem_univ _)

omit h01 in
theorem wall_of_le {x : ℝ} (hx : x ≤ t 0) : wallFn t x = 1 := by simp [wallFn, step, hx]

theorem wall_of_ge {x : ℝ} (hx : t (0 + 1) ≤ x) : wallFn t x = 0 := by
  obtain ⟨-, -, c1, -⟩ := wall_conds h01
  have h0 : ¬ x ≤ t 0 := not_le.mpr (h01.trans_le hx)
  rcases hx.lt_or_eq with hx | hx
  · simp [wallFn, step, h0, not_le.mpr hx]
  · rw [← hx]; simp [wallFn, step, not_le.mpr h01, c1]

theorem wall_good1 : Good1 (wallFn t) := by
  obtain ⟨c0, c0', c1, c1'⟩ := wall_conds h01
  have cc : Continuous (cellFn t 0 0) :=
    continuous_iff_continuousAt.2 fun x => (cellFn_hasDerivAt t 0 0 x).continuousAt
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := t 0) (b := t (0 + 1))).exists_bound_of_continuousOn
    cc.continuousOn
  have cd : Continuous (wallFnD t) :=
    (LipOn.lipschitzWith (K := cellLip t 0 0) fun x _ y _ => wall_lip h01 x y).continuous
  obtain ⟨M1, hM1⟩ := bdd_of_zero_outside cd (t 0) (t (0 + 1)) fun x hx => by
    rw [wallFnD_eq h01]
    rcases hx with hx | hx
    · exact twoCell_of_lt hx
    · exact twoCell_of_gt h01.le hx
  refine ⟨wallFnD t, max 1 C, M1, cellLip t 0 0, cellLip_nonneg t 0 0, wall_hasDerivAt h01, fun x => ?_,
    hM1, wall_lip h01⟩
  by_cases h0 : x ≤ t 0
  · rw [wall_of_le h0]; simp
  by_cases h1 : x ≤ t (0 + 1)
  · have : wallFn t x = cellFn t 0 0 x := by simp [wallFn, step, h0, h1]
    rw [this]
    exact (by simpa [Real.norm_eq_abs] using hC x ⟨(not_le.mp h0).le, h1⟩ : |cellFn t 0 0 x| ≤ C).trans
      (le_max_right _ _)
  · rw [wall_of_ge h01 (not_le.mp h1).le]; simp

/-- For `ξ ≥ t 0`, `Ã` is the value function of knot `0`. -/
theorem wall_eq_basis (n : ℕ) {x : ℝ} (hx : t 0 ≤ x) : wallFn t x = basisFn t n 0 x := by
  obtain ⟨c0, -, -, -⟩ := wall_conds h01
  have e : basisFn t n 0 = valFn t n 0 := basisFn_val n 0
  rw [e, valFn, knotGen_zero]
  rcases hx.lt_or_eq with hx | hx
  · rw [twoCell_apply]
    simp [wallFn, step, not_le.mpr hx, not_lt.mpr hx.le]
  · rw [← hx, twoCell_of_mem_left le_rfl le_rfl, wall_of_le le_rfl, c0]

end Wall

/-! ## B3. The index map and the stream -/

/-- Unconstrained dof number of the tensor dof `(a, b)`: `1 + (a-2)(Ma-2) + (b = 0 ? 0 : b-1)`, `Ma = 296`. -/
def dofIdx (a b : ℕ) : ℕ := 1 + (a - 2) * 294 + (if b = 0 then 0 else b - 1)

/-- The index map of spec §3 (`Na = 3218`, `Ma = 296`): `some 0` for the common wall value (`a = 0`,
`b ≡ 0 mod 6`); `none` for a constrained dof (`a ∈ {0, 1, Na-2, Na-1}` or `b ∈ {1, Ma-1}`; the programs read
`x[N] = 0` there); otherwise `some (dofIdx a b)`. -/
def dofNum (a b : ℕ) : Option ℕ :=
  if a = 0 ∧ b % 6 = 0 then some 0
  else if a = 0 ∨ a = 1 ∨ a = 3216 ∨ a = 3217 ∨ b = 1 ∨ b = 295 then none
  else some (dofIdx a b)

-- Controls on the index map: the wall value, constrained dofs, the first and the last stream dof
-- (`N_ψ = 944917` stream entries, spec §1), and the radial/angular order (`n` grows by `Ma - 2` in `a`).
example : dofNum 0 0 = some 0 ∧ dofNum 0 294 = some 0 ∧ dofNum 0 2 = none ∧ dofNum 1 0 = none ∧
    dofNum 5 1 = none ∧ dofNum 5 295 = none ∧ dofNum 3216 0 = none ∧ dofNum 2 0 = some 1 ∧
    dofNum 2 2 = some 2 ∧ dofNum 3 0 = some 295 ∧ dofNum 3215 294 = some 944916 := by decide

/-- The coefficient of the tensor dof `(a, b)`: `x n` for `dofNum a b = some n`, `0` if constrained. -/
def coefAt (x : ℕ → ℂ) (a b : ℕ) : ℂ := (dofNum a b).elim 0 x

/-- Radial basis function `A_a = basisFn bx 536 a`. -/
def A (a : ℕ) : ℝ → ℝ := basisFn bx 536 a

/-- Angular basis function `B_b = basisFn θk 49 b` (on `[0, π]`). -/
def B (b : ℕ) : ℝ → ℝ := basisFn θk 49 b

/-- The angular dofs carried by the stream: `b < 296`, `b ∉ {1, 295}`. -/
def angIdx : Finset ℕ := (Finset.range 296).filter fun b => b ≠ 1 ∧ b ≠ 295

/-- The stream in the variables `(ξ, φ)`, `φ = ρ θ ∈ [0, π]`. -/
def psiAt (x : ℕ → ℂ) (ξ φ : ℝ) : ℂ :=
  x 0 * ((wallFn bx ξ * ∑ j ∈ Finset.range 50, B (6 * j) φ : ℝ) : ℂ) +
    ∑ a ∈ Finset.Ico 2 3216, ∑ b ∈ angIdx, x (dofIdx a b) * ((A a ξ * B b φ : ℝ) : ℂ)

/-- The full tensor sum over all `Na · Ma` dofs with the coefficients of the index map. -/
def fullSum (x : ℕ → ℂ) (ξ φ : ℝ) : ℂ :=
  ∑ a ∈ Finset.range 3218, ∑ b ∈ Finset.range 296, coefAt x a b * ((A a ξ * B b φ : ℝ) : ℂ)

theorem coef_row0 (x : ℕ → ℂ) (b : ℕ) : coefAt x 0 b = if b % 6 = 0 then x 0 else 0 := by
  by_cases h : b % 6 = 0 <;> simp [coefAt, dofNum, h]

theorem coef_row_zero (x : ℕ → ℂ) {a : ℕ} (ha : a = 1 ∨ a = 3216 ∨ a = 3217) (b : ℕ) :
    coefAt x a b = 0 := by
  rcases ha with rfl | rfl | rfl <;> simp [coefAt, dofNum]

theorem coef_mid (x : ℕ → ℂ) {a : ℕ} (h2 : 2 ≤ a) (ha : a < 3216) (b : ℕ) :
    coefAt x a b = if b ≠ 1 ∧ b ≠ 295 then x (dofIdx a b) else 0 := by
  have h0 : a ≠ 0 := by omega
  have h1 : a ≠ 1 := by omega
  have h3 : a ≠ 3216 := by omega
  have h4 : a ≠ 3217 := by omega
  by_cases hb1 : b = 1
  · simp [coefAt, dofNum, h0, hb1]
  by_cases hb2 : b = 295
  · simp [coefAt, dofNum, h0, hb2]
  · simp [coefAt, dofNum, h0, h1, h3, h4, hb1, hb2]

/-- Partition of unity for the folded angular value functions (spec §5: the wall value is one constant). -/
theorem pu_B (θ : ℝ) : ∑ j ∈ Finset.range 50, B (6 * j) (rho θ) = 1 := by
  have := sum_val_eq_one θk_strict (by norm_num) (y := rho θ) (by rw [θk_zero, θk_last]; exact rho_mem θ)
  simpa [B] using this

theorem psiAt_eq_fullSum (x : ℕ → ℂ) {ξ : ℝ} (hξ : 0 ≤ ξ) (φ : ℝ) : psiAt x ξ φ = fullSum x ξ φ := by
  have h01 : bx 0 < bx (0 + 1) := bx_strict 0 (by norm_num)
  have hw : wallFn bx ξ = A 0 ξ := wall_eq_basis h01 536 (by rw [bx_zero]; exact hξ)
  have r0 : ∑ b ∈ Finset.range 296, coefAt x 0 b * ((A 0 ξ * B b φ : ℝ) : ℂ) =
      x 0 * ((wallFn bx ξ * ∑ j ∈ Finset.range 50, B (6 * j) φ : ℝ) : ℂ) := by
    simp only [coef_row0, ite_mul, zero_mul]
    rw [show (296 : ℕ) = 6 * 49 + 2 from rfl, sum_mod6 (fun b => x 0 * ((A 0 ξ * B b φ : ℝ) : ℂ)) 49,
      show 49 + 1 = 50 from rfl, hw]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
  have rz : ∀ a, (a = 1 ∨ a = 3216 ∨ a = 3217) →
      ∑ b ∈ Finset.range 296, coefAt x a b * ((A a ξ * B b φ : ℝ) : ℂ) = 0 := fun a ha =>
    Finset.sum_eq_zero fun b _ => by rw [coef_row_zero x ha, zero_mul]
  have rm : ∀ a ∈ Finset.Ico 2 3216,
      ∑ b ∈ Finset.range 296, coefAt x a b * ((A a ξ * B b φ : ℝ) : ℂ) =
        ∑ b ∈ angIdx, x (dofIdx a b) * ((A a ξ * B b φ : ℝ) : ℂ) := fun a ha => by
    obtain ⟨h2, h3⟩ := Finset.mem_Ico.1 ha
    rw [angIdx, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [coef_mid x h2 h3, ite_mul, zero_mul]
  rw [fullSum, show (3218 : ℕ) = 3216 + 1 + 1 from rfl, Finset.sum_range_succ _ (3216 + 1),
    Finset.sum_range_succ _ 3216, ← Finset.sum_range_add_sum_Ico _ (show 2 ≤ 3216 by norm_num),
    Finset.sum_range_succ _ 1, Finset.sum_range_one, r0, rz 1 (Or.inl rfl), rz 3216 (Or.inr (Or.inl rfl)),
    rz (3216 + 1) (Or.inr (Or.inr rfl)), Finset.sum_congr rfl rm, psiAt]
  simp only [add_zero]

/-- B3: on cell `(i, j)` the stream is spec §3's local formula. -/
theorem fullSum_cell (x : ℕ → ℂ) {i j : ℕ} (hi : i < 536) (hj : j < 49) {ξ φ : ℝ}
    (hξ : ξ ∈ Icc (bx i) (bx (i + 1))) (hφ : φ ∈ Icc (θk j) (θk (j + 1))) :
    fullSum x ξ φ = ∑ α ∈ Finset.range 8, ∑ β ∈ Finset.range 8,
      coefAt x (localDof i α) (localDof j β) *
        ((shapeH α (hk bx i) ((ξ - bx i) / hk bx i) * shapeH β (hk θk j) ((φ - θk j) / hk θk j) : ℝ) : ℂ) := by
  have inner : ∀ a, ∑ b ∈ Finset.range 296, coefAt x a b * ((A a ξ * B b φ : ℝ) : ℂ) =
      ∑ β ∈ Finset.range 8, coefAt x a (localDof j β) * ((A a ξ * B (localDof j β) φ : ℝ) : ℂ) :=
    fun a => sum_local _ (by omega) fun b hb hoff => by
      rw [B, basis_off_cell θk_strict (by norm_num) (by omega) hj hoff hφ]; simp
  have outer : ∀ a < 3218, (a < 6 * i ∨ 6 * i + 8 ≤ a) →
      ∑ β ∈ Finset.range 8, coefAt x a (localDof j β) * ((A a ξ * B (localDof j β) φ : ℝ) : ℂ) = 0 :=
    fun a ha hoff => Finset.sum_eq_zero fun β _ => by
      rw [A, basis_off_cell bx_strict (by norm_num) (by omega) hi hoff hξ]; simp
  rw [fullSum, Finset.sum_congr rfl fun a _ => inner a, sum_local _ (show 6 * i + 8 ≤ 3218 by omega) outer]
  refine Finset.sum_congr rfl fun α hα => Finset.sum_congr rfl fun β hβ => ?_
  rw [A, B, basisFn_localDof bx_strict hi (Finset.mem_range.1 hα) hξ,
    basisFn_localDof θk_strict hj (Finset.mem_range.1 hβ) hφ]

end Karman.Wake.TrialStream

namespace Karman.Wake
open Set Real Karman.Hermite1D Karman.TrialAngular TrialStream

/-- The stored trial stream for the coefficient vector `x` (spec §§3–5), a function of `w = ξ + iθ`. -/
def trialPsi (x : ℕ → ℂ) (w : ℂ) : ℂ := psiAt x w.re (rho w.im)

/-- B3: on the cell `[ξ_i, ξ_{i+1}] × [θ_j, θ_{j+1}]` (in `ξ = Re w` and `ρ(Im w)`), `trialPsi` is the local
formula `Σ_{α,β<8} c_{αβ} φ_α((ξ-ξ_i)/h_i; h_i) φ_β((ρθ-θ_j)/k_j; k_j)` of spec §3, with
`c_{αβ} = coefAt x (localDof i α) (localDof j β)`. -/
theorem trialPsi_cell (x : ℕ → ℂ) {i j : ℕ} (hi : i < 536) (hj : j < 49) {w : ℂ}
    (hξ : w.re ∈ Icc (bx i) (bx (i + 1))) (hφ : rho w.im ∈ Icc (θk j) (θk (j + 1))) :
    trialPsi x w = ∑ α ∈ Finset.range 8, ∑ β ∈ Finset.range 8,
      coefAt x (localDof i α) (localDof j β) *
        ((shapeH α (hk bx i) ((w.re - bx i) / hk bx i) *
          shapeH β (hk θk j) ((rho w.im - θk j) / hk θk j) : ℝ) : ℂ) := by
  have h0 : 0 ≤ w.re := by
    have := t_mono bx_strict (Nat.zero_le i) (by omega : i ≤ 536)
    rw [bx_zero] at this
    exact this.trans hξ.1
  rw [trialPsi, psiAt_eq_fullSum x h0]
  exact fullSum_cell x hi hj hξ hφ

theorem trial_regC (x : ℕ → ℂ) : RegC (trialPsi x) := by
  have h01 : bx 0 < bx (0 + 1) := bx_strict 0 (by norm_num)
  have pu := pu_B
  have e : trialPsi x = fun w => x 0 * ((wallFn bx w.re * (fun _ : ℝ => (1 : ℝ)) w.im : ℝ) : ℂ) +
      ∑ a ∈ Finset.Ico 2 3216, ∑ b ∈ angIdx,
        x (dofIdx a b) * ((A a w.re * (fun θ => B b (rho θ)) w.im : ℝ) : ℂ) := by
    funext w
    simp only [trialPsi, psiAt, pu]
  rw [e]
  refine regC_add (regC_tensor (f := wallFn bx) (g := fun _ => 1) (wall_good1 h01) (good1_const 1) (x 0)) ?_
  refine regC_sum _ _ fun a ha => regC_sum _ _ fun b hb =>
    regC_tensor (f := A a) (g := fun θ => B b (rho θ)) ?_ ?_ _
  · obtain ⟨h2, h3⟩ := Finset.mem_Ico.1 ha
    exact basis_good1 bx_strict (by norm_num) h2 (by omega)
  · obtain ⟨hb, h1, h2⟩ : b < 296 ∧ b ≠ 1 ∧ b ≠ 295 := by
      simpa [angIdx] using hb
    obtain ⟨g', K, hK, hd, h0, hπ, hL⟩ :=
      basis_fold_input θk_strict (by norm_num) (b := b) (by omega) h1 (by omega)
    rw [θk_zero, θk_last] at hd hL
    rw [θk_zero] at h0
    rw [θk_last] at hπ
    exact fold_good1 hK hd h0 hπ hL

/-- B4: every stored trial stream satisfies the interface of `Karman.StreamHyp`. -/
theorem trial_streamHyp (x : ℕ → ℂ) : StreamHyp (trialPsi x) (x 0) ξL where
  diff := (trial_regC x).1
  lip := (trial_regC x).lipschitz
  bound := (trial_regC x).2.1
  periodic := fun w => by
    have hre : (w + 2 * (π : ℂ) * Complex.I).re = w.re := by simp
    have him : (w + 2 * (π : ℂ) * Complex.I).im = w.im + 2 * π := by simp
    rw [trialPsi, trialPsi, hre, him, rho_add_two_pi]
  wall := fun w hw => by
    have h01 : bx 0 < bx (0 + 1) := bx_strict 0 (by norm_num)
    have hw0 : w.re ≤ bx 0 := by rw [bx_zero]; exact hw
    have hA : ∀ a ∈ Finset.Ico 2 3216, A a w.re = 0 := fun a ha => by
      obtain ⟨h2, h3⟩ := Finset.mem_Ico.1 ha
      exact basis_zero_left bx_strict (by norm_num) (by omega) (Nat.zero_le _) (by omega) hw0
    have hS : ∑ a ∈ Finset.Ico 2 3216, ∑ b ∈ angIdx,
        x (dofIdx a b) * ((A a w.re * B b (rho w.im) : ℝ) : ℂ) = 0 :=
      Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b _ => by rw [hA a ha]; simp
    rw [trialPsi, psiAt, wall_of_le hw0, pu_B, hS]
    simp
  far := fun w hw => by
    have h01 : bx 0 < bx (0 + 1) := bx_strict 0 (by norm_num)
    have hw' : bx 536 ≤ w.re := hw
    have hA : ∀ a ∈ Finset.Ico 2 3216, A a w.re = 0 := fun a ha => by
      obtain ⟨-, h3⟩ := Finset.mem_Ico.1 ha
      exact basis_zero_right bx_strict (by norm_num) le_rfl (by omega) hw'
    have hW : wallFn bx w.re = 0 :=
      wall_of_ge h01 ((t_mono bx_strict (by norm_num : 0 + 1 ≤ 536) le_rfl).trans hw')
    have hS : ∑ a ∈ Finset.Ico 2 3216, ∑ b ∈ angIdx,
        x (dofIdx a b) * ((A a w.re * B b (rho w.im) : ℝ) : ℂ) = 0 :=
      Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b _ => by rw [hA a ha]; simp
    rw [trialPsi, psiAt, hW, hS]
    simp

end Karman.Wake

#print axioms Karman.Wake.trialPsi_cell
#print axioms Karman.Wake.trial_streamHyp
