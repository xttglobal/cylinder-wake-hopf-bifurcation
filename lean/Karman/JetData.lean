import Karman.Localization
import Karman.Sha256

/-!
# Absolute coefficient sums for the two-variable trial modes

Run `python3 lean/tools/extract_jet.py` from the repository root to select the
seven tables from `../karmanhopf/runs/jetC_data.npz`, archive SHA-256
`b483ffd583befe97a9b829c54270ecc1a815d3a02b815731ced479b6e3294d6c`.
The resulting `data/jet.hex`, SHA-256
`e5514d00beffb3a2e896cdbaa5390e17647473a946a731cdc0472b045aa97b3b`,
is part of these definitions: `table` holds its 397 words as literals, and `#guard`s
check the file's digest and that `table` is its exact reading. As in `Karman.BaseData`,
each word has a sign digit, three hex digits for the denominator exponent, sixteen for
the absolute numerator and one separator. Complex entries have consecutive real and imaginary
words. All tables are in row-major order.

The sums use `../karmanhopf/tools/localize.py`, lines 16–55, with the choices
in `refine.py` and `tight.py`. No numerical comparison is asserted here.
-/

noncomputable section
namespace Karman.Wake
namespace JetData

private def words : String := include_str "data/jet.hex"

private def digit (s : String) (i : ℕ) : ℕ :=
  if h : i < s.utf8ByteSize then
    let c := (s.getUTF8Byte ⟨i⟩ h).toNat
    if c ≤ 57 then c - 48 else c - 87
  else 0

private def readHex (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 16 * readHex i n + digit words (i + n)

/-- The words of `data/jet.hex` as literals: (negative, denominator exponent, absolute numerator).
The `#guard`s below check at elaboration, by compiled evaluation, that the file has the digest of the
docstring and that this table is its exact reading; the kernel never reads the string. -/
def table : Array (Bool × ℕ × ℕ) := #[
  (false, 49, 7106795989590311),
  (false, 51, 2845769959205973),
  (false, 55, 1205627512078907),
  (false, 58, 8004654656178583),
  (false, 51, 4101741370399307),
  (false, 53, 6060821526047901),
  (false, 71, 7277010415597919),
  (false, 69, 4781658953692377),
  (false, 92, 4709669015361423),
  (false, 67, 6325325767340167),
  (false, 71, 1809131031940439),
  (false, 67, 2468483668476489),
  (false, 77, 6747212708799955),
  (false, 75, 7616923911004647),
  (false, 75, 3976780443853049),
  (false, 65, 176886573903355),
  (false, 69, 2822235359859547),
  (false, 72, 7497444471839283),
  (false, 61, 405517924639),
  (false, 84, 5416202097820649),
  (false, 85, 7581215490295633),
  (false, 86, 2650283138704035),
  (false, 66, 6406477990287583),
  (false, 70, 3546438177382763),
  (false, 66, 1236128411813969),
  (false, 74, 7637579018230183),
  (false, 72, 1536311664634401),
  (false, 76, 8522890364026927),
  (false, 70, 5303956656060653),
  (false, 70, 4934044755967061),
  (false, 72, 6119943017985981),
  (false, 72, 632596909468221),
  (false, 78, 68174555044289),
  (false, 84, 2744412369317043),
  (false, 86, 1725727433617801),
  (false, 79, 3631831132455249),
  (false, 87, 7981694486815155),
  (false, 88, 6105836823900645),
  (false, 94, 4156664096144281),
  (false, 95, 6070961679383581),
  (false, 96, 2307344849671109),
  (false, 105, 5795254013785691),
  (false, 102, 735954226550197),
  (false, 107, 6245898144155651),
  (false, 114, 6576193325694857),
  (false, 119, 6779892943756989),
  (false, 118, 3451377699662665),
  (false, 119, 1875000014524221),
  (false, 79, 1159034870743137),
  (false, 90, 4938428452522437),
  (false, 93, 8693632559445493),
  (false, 97, 5163354735782005),
  (false, 96, 1643555790768935),
  (false, 101, 8018238588053125),
  (false, 108, 5647294646124691),
  (false, 108, 4689132131966223),
  (false, 111, 7094728391820413),
  (false, 115, 8733683972895903),
  (false, 115, 859749464599931),
  (false, 115, 749216217647061),
  (false, 120, 3627041455821065),
  (false, 53, 9007199254737941),
  (false, 58, 2742570255021143),
  (false, 60, 3967771488427117),
  (false, 65, 3852320736117303),
  (false, 64, 1348145640437193),
  (false, 69, 7537875734198971),
  (false, 48, 281474976740851),
  (false, 60, 4788411437572887),
  (false, 61, 2850296498269711),
  (false, 64, 1593139295036031),
  (false, 64, 1002055771603285),
  (false, 69, 5040188210917477),
  (false, 85, 4731274386761987),
  (false, 91, 3136014883888987),
  (false, 93, 5781274387348177),
  (false, 97, 556376427830029),
  (false, 100, 4531220831336971),
  (false, 102, 4923007403396273),
  (false, 81, 2933062791448545),
  (false, 92, 4645284947221313),
  (false, 94, 8308785571846865),
  (false, 98, 2257346733795467),
  (false, 100, 7868397794922301),
  (false, 100, 1190370697409319),
  (true, 84, 8741574106779727),
  (false, 80, 183832277341301),
  (false, 82, 6425102814732683),
  (false, 85, 2927335199407767),
  (false, 84, 6877955058261191),
  (true, 84, 3957976456360431),
  (true, 88, 4191538020422083),
  (true, 89, 3651763509912565),
  (true, 87, 1378675228679499),
  (false, 95, 4606459380372103),
  (true, 91, 3126644675126951),
  (false, 93, 5332163628354135),
  (false, 76, 278605705471665),
  (true, 79, 7585938215307213),
  (false, 86, 822383163812105),
  (false, 89, 5372109935121453),
  (false, 90, 6398105799469971),
  (false, 91, 5849620986139151),
  (true, 96, 7207489327252369),
  (true, 92, 636825760076861),
  (true, 92, 438268748744545),
  (true, 97, 7295118401217745),
  (true, 97, 1988144138704689),
  (false, 102, 1334737119953579),
  (false, 68, 4930293213162697),
  (false, 73, 7848184041415999),
  (false, 87, 1328142508210333),
  (false, 90, 2519418469435677),
  (false, 90, 4058461668874941),
  (true, 92, 2215032394519113),
  (true, 95, 3405983166795269),
  (true, 97, 7994157051411021),
  (true, 96, 4891548505673491),
  (true, 99, 2836684524590231),
  (true, 99, 4959194651151807),
  (false, 101, 7722617158890757),
  (false, 77, 4273019106008133),
  (false, 78, 6479776933895633),
  (true, 98, 5914164779454945),
  (false, 97, 7603674714873707),
  (true, 103, 3947549435981131),
  (false, 98, 4883386956149111),
  (false, 101, 901684160769623),
  (true, 103, 4527652007366373),
  (false, 106, 7536033121159389),
  (true, 104, 7026369948556313),
  (true, 109, 8765855469301845),
  (true, 106, 4621502238601911),
  (false, 75, 6517589384024093),
  (false, 71, 242681631492907),
  (false, 96, 2507713657203353),
  (false, 96, 5195629722539131),
  (false, 97, 2849411152014043),
  (false, 98, 4106054207578371),
  (true, 106, 8216298004643261),
  (true, 97, 126853283288717),
  (true, 102, 1291577835432007),
  (true, 104, 8599597860126945),
  (true, 102, 330153832377497),
  (true, 104, 923771610644185),
  (false, 75, 3973300562277185),
  (true, 81, 7819919846925359),
  (false, 97, 3452189809360535),
  (false, 99, 6514061414578839),
  (false, 98, 2402867037654063),
  (true, 103, 8686743806324503),
  (true, 102, 969224425590347),
  (true, 105, 7564811868177405),
  (true, 103, 1542678481195293),
  (true, 104, 1130682478418373),
  (true, 105, 1032981196371799),
  (false, 112, 5008536814040165),
  (false, 85, 7136496738544849),
  (false, 84, 7672617068049901),
  (true, 96, 8484718754739653),
  (true, 92, 2492650598652311),
  (true, 91, 2351544690240259),
  (true, 91, 623951277027891),
  (true, 101, 2358234395696121),
  (true, 102, 2118325822996173),
  (false, 101, 8615844930879067),
  (true, 103, 5622558549064071),
  (true, 104, 7152086692358359),
  (true, 104, 7108148105393601),
  (false, 85, 8149079800618787),
  (false, 80, 750115714676895),
  (false, 98, 1521714410328007),
  (true, 94, 6609158900798359),
  (true, 92, 4139349414083019),
  (false, 86, 87546005338289),
  (true, 100, 3280905596893483),
  (true, 100, 2868615076784473),
  (true, 101, 2415291173396207),
  (true, 99, 3378094814634663),
  (true, 102, 7981111122168289),
  (false, 105, 4671928151327175),
  (false, 83, 5163047941439793),
  (false, 82, 1939003652062115),
  (true, 94, 5279695820443509),
  (true, 94, 4949854696637603),
  (false, 94, 7262823404304131),
  (false, 93, 6053667071002025),
  (false, 101, 3575641113711333),
  (true, 97, 100204521889055),
  (true, 101, 3021735957602077),
  (true, 100, 2592592930504345),
  (true, 103, 3879100088361457),
  (false, 104, 4006883399687609),
  (false, 81, 515673804666957),
  (true, 85, 972100394444969),
  (true, 95, 3914820830178573),
  (true, 96, 1687322285051333),
  (false, 95, 6216378292738915),
  (true, 97, 4872881355233031),
  (false, 105, 8783310601834429),
  (true, 103, 4618808536061443),
  (true, 104, 7310927565275335),
  (true, 106, 7800454398954675),
  (true, 107, 4083788336016045),
  (true, 109, 1432231499441859),
  (true, 94, 8712728290098991),
  (false, 92, 7787771040072765),
  (false, 102, 2787070811446059),
  (false, 104, 7259789033551507),
  (false, 103, 3456990869977111),
  (false, 102, 4156465574784543),
  (false, 108, 3697335516686109),
  (true, 110, 3455822949179801),
  (false, 110, 6994296281273015),
  (true, 109, 4535215049458315),
  (true, 114, 3910862993067719),
  (true, 109, 957393571062439),
  (false, 92, 6643013905392525),
  (false, 87, 273970567743611),
  (false, 99, 308768405076961),
  (false, 103, 1675446855354067),
  (false, 102, 6263192699602831),
  (false, 104, 8948260951794917),
  (false, 110, 6288524359884409),
  (true, 103, 143596293283139),
  (true, 111, 8606064402887283),
  (true, 109, 6430411506195803),
  (true, 111, 2953453304311235),
  (true, 112, 6705682739987291),
  (false, 92, 3565619470604101),
  (false, 92, 622963631071365),
  (false, 105, 3052756279691195),
  (false, 106, 2129480974876437),
  (false, 104, 7869660664471473),
  (true, 105, 4748737518683295),
  (true, 111, 4578378412445821),
  (true, 110, 5427079766281769),
  (true, 111, 7017694724766489),
  (true, 112, 7566176420289989),
  (true, 113, 4583708123068211),
  (true, 114, 2437341495064529),
  (true, 84, 8741574061105075),
  (false, 84, 2941316298964855),
  (true, 92, 4983549459979077),
  (true, 94, 6247738343277311),
  (true, 93, 4880755459598829),
  (true, 98, 5924033941498931),
  (true, 102, 6205138065929147),
  (true, 100, 6738146361904075),
  (true, 98, 936338948325503),
  (true, 99, 2904663467687027),
  (true, 100, 1478668116576497),
  (true, 103, 8776357710853863),
  (false, 80, 6065183678122877),
  (true, 77, 1885001984237769),
  (true, 91, 3990852107330815),
  (true, 88, 212211594329355),
  (true, 93, 6275667858309553),
  (false, 95, 6407857908654603),
  (true, 101, 6657163386056539),
  (true, 100, 7460003119003691),
  (true, 94, 95074977592857),
  (true, 101, 4900165822816505),
  (true, 102, 4851311709847495),
  (false, 102, 2738272518622147),
  (false, 67, 2465199153942975),
  (false, 72, 3923125806136987),
  (false, 94, 8154766711939087),
  (false, 91, 5014401285526453),
  (false, 93, 5701016835896081),
  (false, 93, 6369128202922327),
  (true, 100, 6827912176629901),
  (true, 101, 2784609966123371),
  (true, 100, 3652914941510753),
  (false, 101, 4556150518039341),
  (false, 106, 4680940444477867),
  (false, 101, 1337749821859533),
  (false, 78, 8545644881820703),
  (false, 78, 6480825791183003),
  (false, 103, 5726977110306865),
  (false, 98, 5452585024043209),
  (false, 99, 1640853899389959),
  (false, 100, 5817556155129499),
  (true, 106, 1389454183245231),
  (false, 105, 2323639945263983),
  (false, 107, 3421834286537859),
  (false, 105, 1854500324000055),
  (false, 109, 4862959367448753),
  (false, 111, 5153069612192625),
  (false, 69, 101840324984967),
  (false, 76, 7765988380123303),
  (true, 101, 5514992799485823),
  (false, 99, 7201796354852049),
  (false, 102, 2569750246609309),
  (false, 100, 4770688875578891),
  (false, 109, 8654882137657381),
  (false, 108, 7656327892580203),
  (false, 108, 7461594537947109),
  (false, 108, 3552678492020345),
  (false, 110, 4929743875266705),
  (true, 111, 4122187526547211),
  (false, 76, 7946710008602145),
  (true, 81, 7821252478443857),
  (false, 98, 970414326467369),
  (false, 97, 536716193985795),
  (false, 101, 3809756670220635),
  (false, 103, 5950622087698547),
  (true, 109, 1919292939344345),
  (false, 111, 1457742809545235),
  (false, 116, 4455577846648661),
  (false, 115, 8188347494251815),
  (true, 115, 3122101051692863),
  (true, 113, 4555975547941237),
  (false, 82, 891541905783991),
  (false, 80, 479427417600517),
  (true, 90, 884752764625093),
  (false, 89, 781494272488391),
  (false, 92, 3456406433760947),
  (false, 90, 2616539282068315),
  (true, 100, 3768419061092837),
  (false, 101, 5526362646163345),
  (true, 99, 3265565578307231),
  (false, 102, 4723235052185561),
  (false, 101, 5468147229198069),
  (false, 100, 4674537544139407),
  (false, 83, 2035979287108147),
  (false, 83, 6000650835356383),
  (true, 91, 888890442882341),
  (true, 92, 5101840634953777),
  (false, 93, 6490874360024713),
  (false, 93, 6518456389753843),
  (false, 98, 2016701487016873),
  (true, 103, 4982483332373971),
  (true, 100, 2090268595688321),
  (true, 99, 3219196985720825),
  (false, 99, 1320777233335875),
  (false, 101, 1544487040676589),
  (false, 81, 1290679176915905),
  (false, 82, 1939049754940969),
  (true, 91, 2970783601641461),
  (false, 92, 2089998591806043),
  (true, 102, 1657939416486323),
  (false, 90, 745279963472039),
  (false, 103, 5902999185546251),
  (true, 99, 2306650068891947),
  (true, 98, 1150796263562607),
  (true, 98, 696870176874559),
  (false, 106, 5013582331985033),
  (false, 103, 2479705947929097),
  (false, 85, 8250711143861329),
  (true, 87, 3888235224882923),
  (false, 94, 5307510323529711),
  (true, 96, 963818409384687),
  (false, 95, 6215372499506909),
  (true, 96, 2436329494074853),
  (true, 103, 7870841945610381),
  (true, 103, 6620975796983917),
  (true, 103, 8161261662497289),
  (true, 105, 5805284191818487),
  (true, 107, 4083788336016049),
  (true, 111, 5728925997767439),
  (false, 95, 6659039769872673),
  (true, 95, 7674625228181361),
  (false, 100, 3286069566106297),
  (true, 99, 1419512982116869),
  (false, 105, 7350414242631399),
  (true, 102, 7974061906776083),
  (false, 108, 3697335516686109),
  (true, 110, 3455822949179801),
  (false, 110, 6288524359884407),
  (true, 108, 4595081385060449),
  (true, 109, 1144594603111455),
  (true, 107, 678384970785221),
  (false, 95, 2278910295184769),
  (false, 95, 3972212816326535),
  (false, 104, 4980836814589639),
  (true, 103, 7098964116861475),
  (true, 103, 4945265840887843),
  (true, 104, 6071376163923393),
  (false, 110, 6994296281273015),
  (true, 108, 2267607524729157),
  (true, 111, 8606064402887283),
  (true, 109, 6430411506195803),
  (true, 111, 7017694724766489),
  (true, 112, 7566176420289991),
  (false, 95, 6400520948106613),
  (true, 96, 5826469297161273),
  (false, 101, 2061689347066423),
  (true, 103, 5223424287343045),
  (false, 105, 6581514216757233),
  (true, 104, 5271762055343623),
  (true, 115, 7821725986135435),
  (true, 111, 3829574284249757),
  (true, 109, 738363326077809),
  (true, 112, 6705682739987291),
  (true, 113, 4583708123068211),
  (true, 115, 4874682990129059)]

#guard Karman.Sha256.hex words.toUTF8 =
  "e5514d00beffb3a2e896cdbaa5390e17647473a946a731cdc0472b045aa97b3b"
#guard table.size * 21 = words.utf8ByteSize
#guard (List.range table.size).all fun i =>
  let w := table[i]!
  w.1 == (digit words (21 * i) != 0) && w.2.1 == readHex (21 * i + 1) 3 &&
    w.2.2 == readHex (21 * i + 4) 16
-- Must fail: a changed numerator is detected.
#guard !((List.range table.size).all fun i =>
  let w := (table.set! 4 (false, 51, 4101741370399308))[i]!
  w.2.2 == readHex (21 * i + 4) 16)

private def dyadic (i : ℕ) : ℝ :=
  let w := table.getD i (false, 0, 0)
  let value := (w.2.2 : ℝ) / 2 ^ w.2.1
  if w.1 then -value else value

-- Nine weights, two 2 × 13 stress tables and two 2 × 6 trial tables.
def up : ℝ := 1.0000001
def weight (i : ℕ) : ℝ := dyadic i * up
def rr (k i : ℕ) : ℝ := dyadic (9 + 13 * k + i)
def dr (k i : ℕ) : ℝ := dyadic (35 + 13 * k + i)
def vv (k j : ℕ) : ℝ := dyadic (61 + 6 * k + j)
def dv (k j : ℕ) : ℝ := dyadic (73 + 6 * k + j)

/-- The stored word `i` (public name for the reading of `table`). -/
def stored (i : ℕ) : ℝ := dyadic i

theorem stored_of {i e N : ℕ} (h : table.getD i (false, 0, 0) = (false, e, N)) :
    stored i = (N : ℝ) / 2 ^ e := by
  simp only [stored, dyadic, h, Bool.false_eq_true, ↓reduceIte]

theorem stored_of_neg {i e N : ℕ} (h : table.getD i (false, 0, 0) = (true, e, N)) :
    stored i = -((N : ℝ) / 2 ^ e) := by
  simp only [stored, dyadic, h, ↓reduceIte]

theorem vv_stored (k j : ℕ) : vv k j = stored (61 + 6 * k + j) := rfl
theorem dv_stored (k j : ℕ) : dv k j = stored (73 + 6 * k + j) := rfl
theorem rr_stored (k i : ℕ) : rr k i = stored (9 + 13 * k + i) := rfl
theorem dr_stored (k i : ℕ) : dr k i = stored (35 + 13 * k + i) := rfl

/-! The stored weights w[0:9] (except w[3]) as exact dyadics: one kernel lookup in `table` each. -/

theorem weight_eq_0 : weight 0 = (7106795989590311 : ℝ) / 2 ^ 49 * up := by
  have h : table.getD 0 (false, 0, 0) = (false, 49, 7106795989590311) := by decide +kernel
  simp only [weight, dyadic, h, Bool.false_eq_true, ↓reduceIte, Nat.cast_ofNat]

theorem weight_eq_1 : weight 1 = (2845769959205973 : ℝ) / 2 ^ 51 * up := by
  have h : table.getD 1 (false, 0, 0) = (false, 51, 2845769959205973) := by decide +kernel
  simp only [weight, dyadic, h, Bool.false_eq_true, ↓reduceIte, Nat.cast_ofNat]

theorem weight_eq_2 : weight 2 = (1205627512078907 : ℝ) / 2 ^ 55 * up := by
  have h : table.getD 2 (false, 0, 0) = (false, 55, 1205627512078907) := by decide +kernel
  simp only [weight, dyadic, h, Bool.false_eq_true, ↓reduceIte, Nat.cast_ofNat]

theorem weight_eq_4 : weight 4 = (4101741370399307 : ℝ) / 2 ^ 51 * up := by
  have h : table.getD 4 (false, 0, 0) = (false, 51, 4101741370399307) := by decide +kernel
  simp only [weight, dyadic, h, Bool.false_eq_true, ↓reduceIte, Nat.cast_ofNat]

theorem weight_eq_5 : weight 5 = (6060821526047901 : ℝ) / 2 ^ 53 * up := by
  have h : table.getD 5 (false, 0, 0) = (false, 53, 6060821526047901) := by decide +kernel
  simp only [weight, dyadic, h, Bool.false_eq_true, ↓reduceIte, Nat.cast_ofNat]

theorem weight_eq_6 : weight 6 = (7277010415597919 : ℝ) / 2 ^ 71 * up := by
  have h : table.getD 6 (false, 0, 0) = (false, 71, 7277010415597919) := by decide +kernel
  simp only [weight, dyadic, h, Bool.false_eq_true, ↓reduceIte, Nat.cast_ofNat]

theorem weight_eq_7 : weight 7 = (4781658953692377 : ℝ) / 2 ^ 69 * up := by
  have h : table.getD 7 (false, 0, 0) = (false, 69, 4781658953692377) := by decide +kernel
  simp only [weight, dyadic, h, Bool.false_eq_true, ↓reduceIte, Nat.cast_ofNat]

theorem weight_eq_8 : weight 8 = (4709669015361423 : ℝ) / 2 ^ 92 * up := by
  have h : table.getD 8 (false, 0, 0) = (false, 92, 4709669015361423) := by decide +kernel
  simp only [weight, dyadic, h, Bool.false_eq_true, ↓reduceIte, Nat.cast_ofNat]

theorem weight_four_nonneg : 0 ≤ weight 4 := by rw [weight_eq_4]; norm_num [up]
theorem weight_five_nonneg : 0 ≤ weight 5 := by rw [weight_eq_5]; norm_num [up]

-- Two 13 × 6 complex tables, P (k = 0) and B (k = 1).
def pairing (k i j : ℕ) : ℂ :=
  let p := 85 + 2 * (78 * k + 6 * i + j)
  ⟨dyadic p, dyadic (p + 1)⟩

-- The first six bidegrees are the trial orders. The full list is the
-- stress order of jetcheck.py, lines 8–10.
def degree : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | 1 => (1, 0)
  | 2 => (0, 1)
  | 3 => (2, 0)
  | 4 => (1, 1)
  | 5 => (0, 2)
  | 6 => (3, 0)
  | 7 => (2, 1)
  | 8 => (1, 2)
  | 9 => (0, 3)
  | 10 => (4, 0)
  | 11 => (3, 1)
  | 12 => (2, 2)
  | _ => (0, 0)

def mon (S D : ℝ) (i : ℕ) : ℝ := S ^ (degree i).1 * D ^ (degree i).2

def stress (S D : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range 13, (rr k i + dr k i) * mon S D i * up

def trial (S D : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range 6, (vv k j + dv k j) * mon S D j * up

def modulus (w : ℂ) : ℝ := ((⌊10 ^ 20 * ‖w‖⌋ : ℝ) + 1) / 10 ^ 20

-- Remove just the two central terms of bidegree (0,1), retaining their errors.
def poly (S D : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range 13, ∑ j ∈ Finset.range 6,
    let coeff := if (i, j) = (0, 2) ∨ (i, j) = (2, 0) then 0 else modulus (pairing k i j)
    let err := (rr k i * dv (1 - k) j + dr k i * (vv (1 - k) j + dv (1 - k) j) +
      0.00000001 * rr k i * vv (1 - k) j) * up + 1 / 10 ^ 135
    (coeff + err) * mon S D i * mon S D j

-- H0 and LC are the binary64 scales in closing.py. The denominator 0.04
-- in the nonlinear remainder is the exact decimal.
def nonlinear (S : ℝ) : ℝ := 0.000025 * (S * H0 / 0.04) ^ 2

def tail (S : ℝ) : ℝ :=
  let x := S * H0 / LC
  x ^ 3 / (1 - x)

def outer : ℝ := LC * 0.000002

def direct (S D G : ℝ) : ℝ :=
  stress S D 0 + LC * G * weight 0 + outer * weight 6 +
    nonlinear S * weight 4 + tail S * trial S D 0

def adjoint (S D G : ℝ) : ℝ :=
  let Z := trial S D 1
  stress S D 1 + (LC * G * weight 1 + outer * weight 7 + nonlinear S * Z) / 0.186 +
    tail S * Z

def flow (S D G : ℝ) : ℝ :=
  LC * G * weight 2 + outer * weight 8 + nonlinear S * weight 3 +
    tail S * trial S D 0 * trial S D 1

def tightG : ℝ := 0.0000000042

end JetData
open JetData

/-- Coefficient of t in the direct stress pairing. -/
def directLead : ℂ := pairing 0 0 2 + pairing 0 2 0

/-- Coefficient of t in the adjoint stress pairing. -/
def adjointLead : ℂ := pairing 1 0 2 + pairing 1 2 0

/-- Direct pairing on the restricted bidisc, as in `refine.eleventh`. -/
def jetRatio (S D : ℝ) : ℝ :=
  let G : ℝ := 0.00000001437
  (poly S D 0 + flow S D G + direct S D G * adjoint S D G / 0.088) / 0.0000167

/-- Direct residual including the perturbation terms for `tight.crossing`. -/
def directResidual (S D : ℝ) : ℝ := direct S D tightG

/-- Adjoint residual including the perturbation terms for `tight.crossing`. -/
def adjointResidual (S D : ℝ) : ℝ := adjoint S D tightG

/-- Adjoint pairing with the full residual product and gap 0.088. -/
def tightRatio (S D : ℝ) : ℝ :=
  (poly S D 1 + flow S D tightG + directResidual S D * adjointResidual S D / 0.088) /
    0.0000167

/-- Adjoint pairing with the corrected adjoint factor from `tight.crossing`. -/
def correctedRatio (S D : ℝ) : ℝ :=
  (poly S D 1 + flow S D tightG + directResidual S D * (0.00004018 + 0.00003437)) /
    0.0000167

#print axioms jetRatio
#print axioms directResidual
#print axioms adjointResidual
#print axioms tightRatio
#print axioms correctedRatio

end Karman.Wake
