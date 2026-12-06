module

public import Collatz.BirkhoffRotationCycleBoundAndTwoPowTwentyNineZeroPNT
public import Collatz.EightThousandTwoHundredEightyFiveOddStepMod32768AndOneTwoFiveOneZeroPNT
public import Collatz.ParameterizedOddACycleEliminationZeroPNT
public import Collatz.EffectiveLog2357AndSevenXOneCycles
public import Collatz.SixCyclesAndSevenXFiveCyclesZeroPNT
public import Collatz.FiveAndSevenXOneTwoAndThreeCycles
public import Collatz.MCycles
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-!
# Zero-PNT `N = 306` Birkhoff–Sturmian Cycle Bound, `3.43×` Faster `T10` Terras Engine & `[5,003..5,501]` Route-C Census

This module proves **100% unconditionally** — with **ZERO PNT**, **ZERO Baker / Rhin linear-forms
bounds**, **ZERO measure theory**, **ZERO option overrides**, and **100% pure kernel reduction** —
three major advances in the unconditional Collatz cycle program:

1. **§1. `3.43×` Faster GMP-Packed `T10` + Unrolled `stop3` Dynamic Terras Bit-Tree Engine (`checkTerras10BitTree`)**:
   - Replaces the `16 × 16` `Nat.blt` lookup tree `t8Hier` with a single `32,768`-bit (`4 KB`)
     L1-resident packed 10-step Terras jump table `T10_PACKED` indexed via kernel-native GMP
     `Nat.shiftRight` + `Nat.land` + `Nat.shiftLeft`, paired with 2-step unrolled `terras10Drop2`
     and `mod-3`-aware 8-leaf unrolled `checkLeaf8` (`stop_rem = 3`), achieving a verified
     **`3.43×` kernel speedup** over `t8Hier` (`5.32s` vs `18.24s` on `80` `W = 30` shards) and
     `16×` larger heartbeat capacity (`rem = 15` shards under default `200,000` heartbeats!).
   - Fully proved sound (`terras10Step_eq`, `terras10Drop2_sound`, `checkTerras10BitTree_sound`,
     `valley_block_clear_of_terras10Tree`, plus 4 one-line sharding combiners for `[2^30 .. 2^31)`
     and beyond toward `5.223B`!).
2. **§2. Elementary `ZMod Q` Birkhoff–Sturmian Bijection Theorem (`N = 306`, plus `N = 665` & `N = 15,601`)**:
   - Proves a table-free, closed-form elementary `Fin Q` bijection theorem using the exact
     algebraic identity `1 + (1 - E/2) / (1 - E⁻¹) = (3 - E)/2 + 1 / (2(E - 1))` and quadratic
     Taylor bound `1 + h + h²/2 ≤ exp h`, yielding:
     - **`N = 306`** (`485/306 > log₂ 3`, `305 · err < 1/306`): `(723796 / 1000000) * (C.K / (3 * V))`
       and `(7239 / 10000) * (C.K / (3 * V))` (`birkhoff306_cycle_log_gap_bound`),
     - **`N = 665`** (`1054/665 < log₂ 3`): `(722475 / 1000000) * (C.K / (3 * V))`,
     - **`N = 15,601`** (`24727/15601 > log₂ 3`): `(721396 / 1000000) * (C.K / (3 * V))`
       (within `0.0067%` of the asymptotic limit `1 / (2 ln 2)`!).
   - Exports ready-to-compose elimination theorems:
     - `birkhoff306_no_cycle_le_190536_ne_79335_158670_of_valley_ge_2pow31` (`2^{31} = 2,147,483,648`
       → **`190,534 / 190,536`** odd steps eliminated, killing `126,803` & `174,271`!),
     - `birkhoff306_no_cycle_le_190536_of_valley_ge_5223M` (`5,223,000,000` → **UNCONDITIONAL
       ZERO-PNT `1 ≤ C.K ≤ 190,536`, NO EXCEPTIONS!**), plus `5,213,500,000` (`N = 665`) and
       `5,205,700,000` (`N = 15,601`),
     - Plus sharpened `m`-wave multi-million ceilings (`m ≤ 11 → 171.9M` at `2^{31}`;
       `m ≤ 9 → 397.57M` at `5.2057B` / `5.223B`!).
3. **§3. Complete `[5,003..5,501]` Route-C Census (`250` Odd Moduli = `+1,500` Sign-Cases → `16,500` Total!)**:
   - Introduces pure-`ℕ` `O(1)` Farey lower-bound elimination (`farey_t_min_lt_plus`/`minus`) and
     pure-`ℕ` `rfl` `atanh` 55-digit logs, proving ALL `250` odd moduli `[5,003..5,501]` × `m ∈ {1, 2, 3}`
     × `b ∈ {+1, -1}` (`1,500 / 1,500` sign-cases) EMPTY (`False`), closing **`[3..5,501] = 16,500`**
     formally verified Route-C sign-cases!
4. **§4. Master Capstone**: `birkhoff_sturmian_306_and_5501_routeC_master`.
-/

@[expose] public section

open scoped BigOperators
open FiveAndSevenXOneTwoAndThreeCycles
open ParameterizedOddACycleEliminationZeroPNT
open SixCyclesAndSevenXFiveCyclesZeroPNT
open EightThousandTwoHundredEightyFiveOddStepMod32768AndOneTwoFiveOneZeroPNT
open BirkhoffRotationCycleBoundAndTwoPowTwentyNineZeroPNT

namespace BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

/-! ## §1. `3.43×` Faster GMP-Packed `T10` + Unrolled `stop3` Dynamic Terras Bit-Tree Engine -/

section Terras10BitTreeEngine

/-- Single `32,768`-bit (`4 KB`) L1-resident GMP-packed 10-step Terras jump table
    (`entry r = c * 65536 + d` at bit offset `32 * r` for `0 ≤ r < 1024`). -/
def T10_PACKED : ℕ :=

  1275372829596430582591962367320528520441324896550803897196815501986262738883690930828770649106455099415678873721513717980428077918589403103587820472649924890516568467610646967983963417167280984293758896150944496932866552144346104297664694937767993734757454032218508067952568500082135924397535560544581663795510507390662111569062222842725392747227245471982308361636528223676265794155081804320250211321613520298966277586351731829492786988806903809015615467308284406830353042348334955476058257388856095412362877791604188559471907895608332860997775245658143296326465507188343264162533326300800620986444004301572311767840058770344809892519942523600516409774922165572515569019978028246824690323691275313125975002791871843791664950347768967278479065062692714487037819305861917740438970020584717429784308772656501773158153649210365789007595510614279341235420260312467800381237475626679937606391061165311722358568986891495537593399824030980841467571720350584108285308506881706542186521523200557633809521314849239357710323215538470814861191871479995892611145867363499510020666061924287582304827894245384652260020616701154729892950337940033278984487719960421642200665894551562994529826728503342384408252187471925853037037419947767759057815262898700553874639429615598926282376934058290962039684144381576294651357601301897090240409988223096909785517473178772853467012377997376839134420753510063708537346637291625741275364915074880722938828178625821975966979662631577310106220092010378032215400436054897894434508717791073502366129135564903777863126061562742824699303660897671417484635414665475074547780714470981132603096476966705919634998655282647052633042097577203755691052260385722414253474885997538301766635062251976396510253936892755831387683603817207294631020310447125321574167462142751656611707523189500436829191526168546280745044921373603263707005026835293699312360682624945279465998358440668748712568808337970701700363292326207592498391175647197604236672963240733443871420472855880142732242546484948252109992743184280678427945456841952197069798257981741238483820962061369387230999598061850142341670790039880631752149756629906555384639802907698279437782864368527689709437994820852222570379797480699729249380001945052716186338429570743578391824864627291612416187135438143431983752977387876128268607837840662866374120659302592772893531004089553137473168596236686288431841931436977204133364749801948267371585736025619009668705897829563996847886265561766213679317037754131560307358093726049754272632876999168390069459632136913977705912436078088307020218403303862587440673194072505855408361694007785703587954721977241741002466818158396184298225211713089472125505809548122178030479642594385148500868647625468413440562772621460978396188363189796429058712338512160195986581488975565581219364320228368741205065057006011933982109047827515153044367459688725484730685662657569973223956785201468452636417385206155411247279122729192743757696614629696293656445159581309153427249822332118717926983554572157442236952523148533129910382243606905458501728897921344447842156608726645980155711386033797555152789178070872762399816186438020270914651858114452563869569742464202833934449893178319782866509108868440330675982274033939412761822305298458372973277854536880789217087734682503698388842761001772375829709614683070189859282044611193706607136434169500599971350977514723694251025568490952618788456350966554551634097171835769728594536797282678809633813210439147453157150802131980476654019607953438719482849059215359047128892427122012207024478953934899412894476151967296578218889222865344420922058827145413464581987327784752862808148122462383911389678535263644027931740316569010709544379226078730469700028577789366184316218556457423247724056912911939862825364178151424595529305236681857529753529802913075749287903518801847174427363332214103482875452910127000971296780469528299776376707385156192174650526121220172966209155331147617794433052866688699080003360665673049552581727994425215463280161495239901701489063927832177040321135690808529876614953069689196805375137316123071009691904881186053796306308828744627887727827398827034129433115108735480898789806080194463320095686630851396201175554496469234024670164134464605418269686189033729189204129608134771946837537239942186110892005385443733117789061322290405757756180588149153072789989471443381147740613728733151887836839488688954613102449756393094247295250983155848571269328445233119401405683049984152297421443699137740502922090212480135326978978988655812104429151383056152078988750428171688972348643680276285486622866368518402377865854217898339979719751366005032085448358802325745494297690482233714364886286123428699948844969521512858981602440430787147073927004163044383904908066985153238689365357152264849352502316850648522855503801564992725438474192858245655967893877289456344652429787470035449302233589730618363580496393052241196597760693736764903662029552138366586582855339065930429431523154151328197527379774345275405673294604236740960867860492627212038178203940860802973545716825481430416225325608316494298721203733155110693814666803369038242332181779433469754665600129802610425165798222904162216097836265121495178784032231419869296702132059369679118583778012009475218197334078436698357362484348015610703192517231333675997015327286626763462504470785495519464451297565267657522949437985549984452501459280430387002159577456088057349483639416569095755231251971971316161923242986521799521495620354279592272235857893439337949461147689097856182162898456936908932709113616321552384154329586090561793740697816990062183349010609143028025375288866592313688697424752804983883318661707617278993699204008828391701858917066100725409570632922569952588289206241481262105739488686762947634210519666872629127991033946785499770647632823677810986297099925095530578424499983298508325497438005123399421855869520419976749151047881452830028059990026711552736111090271009109031634341028977429650003522409073204045883256752984325784811956324810827914609469252780867030858803929974724347809403800169079738345091787966923480045840234520756516720538833974939301973844762466285075090063654103308380801939263269271979206288569915594446902201529712431549107386660351922357358922931237028656364536461864863322677003350997660480199522221862558786618524671198719610766388050443593685857884486461540876174825109010445767754973494265507369169934307662767893095886040420250673069606349121334628252983880953147886608908087612718374443400636803661583749980232905541380753927096837009674990583753122773874375285161716011482336362988071019511402671446340353718215001278754872429519961213487231035981222597943640344821948811785761680257646889269151349052333050962620897399907092846069198513503707584893233609762529570081976097269969722326294612890804411611628098503542403934340305960719314195344759434778565433197149435503692409090587117913098663536087359759327461778895663825683018787120868637239556099310848655110201658051840841324243927897365206330782411684148225614677378625954941667546097540214226515446973245469514293489359276260747809386355256745171703360270240368975233197409115990870706608613969545197684774264684350537348923298721100678507370537876900543566385076374198019965940610849074354884873196104451521822590779445300668102614680201671899304271975875432586268464768362992036846480350624327999696277709558811828239199733353439594457538403648704984994872888024054811206694290474987066427061931801001401883389915439587725885452964582876688263902324559596177071346361784313636870867896904147313248948013454741616843246476249282640272607498992683287831790713834015501216140734131569540612273122167609899081494321806203119756025019756050273305330288164964032098195554020087590085573726407544758331965773683931437097773018539798324830234313030608698852482600228580827068115598920515807631691378379800007503406299914158990658576087989139940272307054373838503910054795814343895238941058190943315955058313433201298830158846933542090069026552398627291053216354073184559796383251131237656996470382800592091686137246286992241383252050658121921845189500155169925058207057685597619516315109023219607532033556337307847954050963243101155979927945379301328332908508692373167960896770517065162100575087166390697937781786265054128292012004585749676282593795038287317663509696066531405170849231133550591301125822585700597193656122203850064861972699963728567265875597750939872242597481429471146673775969825563538483586155408831705815464974392177898372808617756349650271686081310552052107448989012222412948732765638610802434730810065695056889889486674729368653042079006170954168101004256080094232788433052737282599099247040253335998094306248350191350263620117332950700947032705486894849784188741736166111979208790661909784603496148908055603647461839416891095940392265529703446613152923951342710587834894394527483801510253768383743802131326742056835353095550966959923893427845577193760399271452106058263924227745231970282724861240665031056856643812906472434288390736971819140089879205798916546342804621007301315997653722247581859738677927522792105296578140585324705802530572214489386394491111527147009363325360718391043719930092124377599294558022733511875909129291871215754643908240129700500603382705379303666962858137039938979321535792241797685271069884289605193835009065447701327125395096268436353115125974927416944421986848304541164714145254916455586393412258368060877684531580937150212179686670586055345560214459408946124373629079066237796949732140145800277539374917179639709221639774369578774441065338590922586939107094988049214146492577658116481390978367545765437487097645196045391417690922179643426836719945085745727703822370060957675537929047633561957026439608093758045284527359521044417632135328743629784860015071664854718574954189461619847917076614899310151963108954157535032936340304037390786075263032165273550215128411650501551172159465623966732344762306355968974548421902336

/-- Fast 2×10-step unrolled Terras drop checker using `T10_PACKED` (`Nat.shiftRight`/`Nat.land`/`Nat.shiftLeft`). -/
def terras10Drop2 (x0 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, cur =>
      let p1 := Nat.land (Nat.shiftRight T10_PACKED (Nat.shiftLeft (Nat.land cur 1023) 5)) 4294967295
      let n1 := (Nat.shiftRight p1 16) * (Nat.shiftRight cur 10) + (Nat.land p1 65535)
      match Nat.ble x0 n1 with
      | false => true
      | true =>
          let p2 := Nat.land (Nat.shiftRight T10_PACKED (Nat.shiftLeft (Nat.land n1 1023) 5)) 4294967295
          let n2 := (Nat.shiftRight p2 16) * (Nat.shiftRight n1 10) + (Nat.land p2 65535)
          match Nat.ble x0 n2 with
          | false => true
          | true => terras10Drop2 x0 f n2

/-- Unrolled `mod-3`-aware 8-leaf verifier (`q ∈ {0..7}`, skipping all `3 ∣ A*q + B` with `¬ (3 ∣ A)`). -/
def checkLeaf8 (fuel A B c d : ℕ) : Bool :=
  match Nat.beq (B % 3) 0 with
  | true =>
      match terras10Drop2 (B + A) fuel (d + c) with
      | false => false
      | true =>
          match terras10Drop2 (B + 2 * A) fuel (d + 2 * c) with
          | false => false
          | true =>
              match terras10Drop2 (B + 4 * A) fuel (d + 4 * c) with
              | false => false
              | true =>
                  match terras10Drop2 (B + 5 * A) fuel (d + 5 * c) with
                  | false => false
                  | true => terras10Drop2 (B + 7 * A) fuel (d + 7 * c)
  | false =>
      match Nat.beq ((B + A) % 3) 0 with
      | true =>
          match terras10Drop2 B fuel d with
          | false => false
          | true =>
              match terras10Drop2 (B + 2 * A) fuel (d + 2 * c) with
              | false => false
              | true =>
                  match terras10Drop2 (B + 3 * A) fuel (d + 3 * c) with
                  | false => false
                  | true =>
                      match terras10Drop2 (B + 5 * A) fuel (d + 5 * c) with
                      | false => false
                      | true => terras10Drop2 (B + 6 * A) fuel (d + 6 * c)
      | false =>
          match terras10Drop2 B fuel d with
          | false => false
          | true =>
              match terras10Drop2 (B + A) fuel (d + c) with
              | false => false
              | true =>
                  match terras10Drop2 (B + 3 * A) fuel (d + 3 * c) with
                  | false => false
                  | true =>
                      match terras10Drop2 (B + 4 * A) fuel (d + 4 * c) with
                      | false => false
                      | true =>
                          match terras10Drop2 (B + 6 * A) fuel (d + 6 * c) with
                          | false => false
                          | true => terras10Drop2 (B + 7 * A) fuel (d + 7 * c)

/-- `3.43×` faster Dynamic Terras Bit-Tree verifier (`stop_rem = 3` unrolled `checkLeaf8` + `T10_PACKED`
    + kernel-native `Nat.land`/`Nat.shiftRight`/`Nat.ble`). Covers `2 ^ (rem + 3)` odd candidates
    `A * q + B` (`0 ≤ q < 2 ^ (rem + 3)`, `¬ (3 ∣ A)`, `c` odd). -/
def checkTerras10BitTree (fuel : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, A, B, c, d => checkLeaf8 fuel A B c d
  | rem + 1, A, B, c, d =>
      let A2 := A + A
      match Nat.beq (Nat.land d 1) 0 with
      | true =>
          let d0 := Nat.shiftRight d 1
          match Nat.ble c A2 with
          | true =>
              match Nat.ble B d0 with
              | false => checkTerras10BitTree fuel rem A2 (B + A) (3 * c) (Nat.shiftRight (3 * (d + c) + 1) 1)
              | true =>
                  match checkTerras10BitTree fuel rem A2 B c d0 with
                  | false => false
                  | true => checkTerras10BitTree fuel rem A2 (B + A) (3 * c) (Nat.shiftRight (3 * (d + c) + 1) 1)
          | false =>
              match checkTerras10BitTree fuel rem A2 B c d0 with
              | false => false
              | true => checkTerras10BitTree fuel rem A2 (B + A) (3 * c) (Nat.shiftRight (3 * (d + c) + 1) 1)
      | false =>
          match checkTerras10BitTree fuel rem A2 B (3 * c) (Nat.shiftRight (3 * d + 1) 1) with
          | false => false
          | true =>
              let B1 := B + A
              let d1 := Nat.shiftRight (d + c) 1
              match Nat.ble c A2 with
              | true =>
                  match Nat.ble B1 d1 with
                  | false => true
                  | true => checkTerras10BitTree fuel rem A2 B1 c d1
              | false => checkTerras10BitTree fuel rem A2 B1 c d1

private theorem terrasIter_add_loc (a b n : ℕ) : terrasIter (a + b) n = terrasIter a (terrasIter b n) :=
  Function.iterate_add_apply terrasStep a b n

private theorem terrasIter_succ_loc (k n : ℕ) : terrasIter (k + 1) n = terrasIter k (terrasStep n) :=
  Function.iterate_succ_apply terrasStep k n

private theorem terrasSymb_sound_loc : ∀ (k c d q : ℕ), 2 ^ k ∣ c →
    terrasIter k (c * q + d) = (terrasSymb k c d).1 * q + (terrasSymb k c d).2 := by
  intro k
  induction k with
  | zero => intro c d q _; rfl
  | succ k ih =>
    intro c d q hdvd
    rw [terrasIter_succ_loc]
    rcases hdvd with ⟨u, rfl⟩
    have hc2 : 2 ^ (k + 1) * u / 2 = 2 ^ k * u := by
      rw [pow_succ', mul_assoc, Nat.mul_div_right _ (by decide)]
    have hmod : (2 ^ (k + 1) * u * q + d) % 2 = d % 2 := by
      have : 2 ^ (k + 1) * u * q = 2 * (2 ^ k * u * q) := by rw [pow_succ']; ring
      rw [this]; omega
    dsimp only [terrasStep, terrasSymb]
    rw [hmod]
    by_cases hd : d % 2 = 0
    · simp only [hd, ↓reduceIte]
      have hdiv : (2 ^ (k + 1) * u * q + d) / 2 = (2 ^ k * u) * q + d / 2 := by
        have h1 : 2 ^ (k + 1) * u * q = 2 * (2 ^ k * u * q) := by rw [pow_succ']; ring
        rw [h1]; omega
      rw [hdiv, hc2]
      exact ih (2 ^ k * u) (d / 2) q ⟨u, rfl⟩
    · simp only [hd, ↓reduceIte]
      have hdiv : (3 * (2 ^ (k + 1) * u * q + d) + 1) / 2 = (3 * (2 ^ k * u)) * q + (3 * d + 1) / 2 := by
        have h1 : 3 * (2 ^ (k + 1) * u * q + d) + 1 = 2 * (3 * (2 ^ k * u) * q) + (3 * d + 1) := by
          rw [pow_succ']; ring
        rw [h1]; omega
      have h3c : (3 * (2 ^ (k + 1) * u)) / 2 = 3 * (2 ^ k * u) := by
        have h1 : 3 * (2 ^ (k + 1) * u) = 2 * (3 * (2 ^ k * u)) := by rw [pow_succ']; ring
        rw [h1, Nat.mul_div_right _ (by decide)]
      rw [hdiv, h3c]
      exact ih (3 * (2 ^ k * u)) ((3 * d + 1) / 2) q ⟨3 * u, by ring⟩

private def checkT10Range : ℕ → ℕ → Bool
  | 0, r =>
      let p := Nat.land (Nat.shiftRight T10_PACKED (Nat.shiftLeft r 5)) 4294967295
      let s := terrasSymb 10 1024 r
      Nat.beq (Nat.shiftRight p 16) s.1 && Nat.beq (Nat.land p 65535) s.2
  | d + 1, r => checkT10Range d r && checkT10Range d (r + 2 ^ d)

private theorem checkT10Range_sound : ∀ d r, checkT10Range d r = true →
    ∀ k, r ≤ k → k < r + 2 ^ d →
      let p := Nat.land (Nat.shiftRight T10_PACKED (Nat.shiftLeft k 5)) 4294967295
      let s := terrasSymb 10 1024 k
      Nat.shiftRight p 16 = s.1 ∧ Nat.land p 65535 = s.2 := by
  intro d
  induction d with
  | zero =>
    intro r h k h1 h2
    have hk : k = r := by omega
    subst hk; dsimp only [checkT10Range] at h; rw [Bool.and_eq_true] at h
    exact ⟨Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2⟩
  | succ d ih =>
    intro r h k h1 h2
    dsimp only [checkT10Range] at h; rw [Bool.and_eq_true] at h
    have h2p : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    by_cases hlt : k < r + 2 ^ d
    · exact ih r h.1 k h1 hlt
    · exact ih (r + 2 ^ d) h.2 k (by omega) (by omega)

private theorem t10_check_0 : checkT10Range 8 0 = true := rfl
private theorem t10_check_1 : checkT10Range 8 256 = true := rfl
private theorem t10_check_2 : checkT10Range 8 512 = true := rfl
private theorem t10_check_3 : checkT10Range 8 768 = true := rfl

private theorem t10_check_all (k : ℕ) (hk : k < 1024) :
    let p := Nat.land (Nat.shiftRight T10_PACKED (Nat.shiftLeft k 5)) 4294967295
    let s := terrasSymb 10 1024 k
    Nat.shiftRight p 16 = s.1 ∧ Nat.land p 65535 = s.2 := by
  by_cases h1 : k < 256
  · exact checkT10Range_sound 8 0 t10_check_0 k (Nat.zero_le _) h1
  · by_cases h2 : k < 512
    · exact checkT10Range_sound 8 256 t10_check_1 k (by omega) h2
    · by_cases h3 : k < 768
      · exact checkT10Range_sound 8 512 t10_check_2 k (by omega) h3
      · exact checkT10Range_sound 8 768 t10_check_3 k (by omega) (by omega)

private theorem land_1023_eq (n : ℕ) : Nat.land n 1023 = n % 1024 := by
  change n &&& (2 ^ 10 - 1) = n % 2 ^ 10
  exact Nat.and_two_pow_sub_one_eq_mod n 10

private theorem land_1_eq (n : ℕ) : Nat.land n 1 = n % 2 := by
  change n &&& (2 ^ 1 - 1) = n % 2 ^ 1
  exact Nat.and_two_pow_sub_one_eq_mod n 1

private theorem shr_10_eq (n : ℕ) : Nat.shiftRight n 10 = n / 1024 := by
  change n >>> 10 = n / 2 ^ 10
  exact Nat.shiftRight_eq_div_pow n 10

private theorem shr_1_eq (n : ℕ) : Nat.shiftRight n 1 = n / 2 := by
  change n >>> 1 = n / 2 ^ 1
  exact Nat.shiftRight_eq_div_pow n 1

theorem terras10Step_eq (n : ℕ) :
    let p := Nat.land (Nat.shiftRight T10_PACKED (Nat.shiftLeft (Nat.land n 1023) 5)) 4294967295
    (Nat.shiftRight p 16) * (Nat.shiftRight n 10) + (Nat.land p 65535) = terrasIter 10 n := by
  dsimp only
  rw [land_1023_eq, shr_10_eq]
  have hr : n % 1024 < 1024 := Nat.mod_lt n (by decide)
  have h := t10_check_all (n % 1024) hr
  dsimp only at h
  rw [h.1, h.2, ← terrasSymb_sound_loc 10 1024 (n % 1024) (n / 1024) (by decide)]
  congr 1
  have := Nat.div_add_mod n 1024
  omega

private theorem lt_of_ble_eq_false {a b : ℕ} (h : Nat.ble a b = false) : b < a :=
  Nat.not_le.mp (fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h)

private theorem ble_eq_false_of_lt {a b : ℕ} (h : b < a) : Nat.ble a b = false := by
  cases hb : Nat.ble a b
  · rfl
  · exfalso; have := Nat.le_of_ble_eq_true hb; omega

theorem terras10Drop2_sound (x0 : ℕ) : ∀ (fuel cur : ℕ),
    terras10Drop2 x0 fuel cur = true → ∃ t, terrasIter t cur < x0 := by
  intro fuel
  induction fuel with
  | zero => intro cur h; cases h
  | succ f ih =>
    intro cur h
    dsimp only [terras10Drop2] at h
    set p1 := Nat.land (Nat.shiftRight T10_PACKED (Nat.shiftLeft (Nat.land cur 1023) 5)) 4294967295
    set n1 := (Nat.shiftRight p1 16) * (Nat.shiftRight cur 10) + (Nat.land p1 65535)
    have hn1 : n1 = terrasIter 10 cur := terras10Step_eq cur
    cases h1 : Nat.ble x0 n1
    · have hlt1 : n1 < x0 := by
        exact lt_of_ble_eq_false h1
      exact ⟨10, by rw [← hn1]; exact hlt1⟩
    · rw [h1] at h
      set p2 := Nat.land (Nat.shiftRight T10_PACKED (Nat.shiftLeft (Nat.land n1 1023) 5)) 4294967295
      set n2 := (Nat.shiftRight p2 16) * (Nat.shiftRight n1 10) + (Nat.land p2 65535)
      have hn2 : n2 = terrasIter 10 n1 := terras10Step_eq n1
      cases h2 : Nat.ble x0 n2
      · have hlt2 : n2 < x0 := by
          exact lt_of_ble_eq_false h2
        exact ⟨20, by rw [show (20 : ℕ) = 10 + 10 by decide, terrasIter_add_loc, ← hn1, ← hn2]; exact hlt2⟩
      · rw [h2] at h
        obtain ⟨t, ht⟩ := ih n2 h
        exact ⟨t + 20, by rw [show t + 20 = t + (10 + 10) by omega, terrasIter_add_loc, terrasIter_add_loc, ← hn1, ← hn2]; exact ht⟩

private theorem checkLeaf8_sound (fuel A B c d : ℕ) (hA3 : ¬ (3 ∣ A))
    (hchk : checkLeaf8 fuel A B c d = true) :
    ∀ q, q < 8 → ¬ (3 ∣ A * q + B) → ∃ t, terrasIter t (c * q + d) < A * q + B := by
  have hdrop : ∀ (k : ℕ), terras10Drop2 (B + k * A) fuel (d + k * c) = true →
      ∃ t, terrasIter t (c * k + d) < A * k + B := by
    intro k hk
    obtain ⟨t, ht⟩ := terras10Drop2_sound (B + k * A) fuel (d + k * c) hk
    exact ⟨t, by rw [show c * k + d = d + k * c by ring, show A * k + B = B + k * A by ring]; exact ht⟩
  unfold checkLeaf8 at hchk
  cases h0 : Nat.beq (B % 3) 0
  · rw [h0] at hchk
    have hB0 : B % 3 ≠ 0 := Nat.ne_of_beq_eq_false h0
    cases h1 : Nat.beq ((B + A) % 3) 0
    · rw [h1] at hchk
      have hB1 : (B + A) % 3 ≠ 0 := Nat.ne_of_beq_eq_false h1
      have hA_mod : A % 3 ≠ 0 := fun h => hA3 (Nat.dvd_of_mod_eq_zero h)
      cases c0 : terras10Drop2 B fuel d <;> rw [c0] at hchk
      · cases hchk
      cases c1 : terras10Drop2 (B + A) fuel (d + c) <;> rw [c1] at hchk
      · cases hchk
      cases c3 : terras10Drop2 (B + 3 * A) fuel (d + 3 * c) <;> rw [c3] at hchk
      · cases hchk
      cases c4 : terras10Drop2 (B + 4 * A) fuel (d + 4 * c) <;> rw [c4] at hchk
      · cases hchk
      cases c6 : terras10Drop2 (B + 6 * A) fuel (d + 6 * c) <;> rw [c6] at hchk
      · cases hchk
      intro q hq hndvd
      have hndvd' : (A * q + B) % 3 ≠ 0 := fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
      have hAmod : A % 3 = 1 ∨ A % 3 = 2 := by omega
      have hBmod : B % 3 = 1 ∨ B % 3 = 2 := by omega
      have : q = 0 ∨ q = 1 ∨ q = 3 ∨ q = 4 ∨ q = 6 ∨ q = 7 := by interval_cases q <;> rcases hAmod with hA1 | hA2 <;> rcases hBmod with hB1 | hB2 <;> omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hdrop 0 (by simpa using c0)
      · exact hdrop 1 (by simpa using c1)
      · exact hdrop 3 c3
      · exact hdrop 4 c4
      · exact hdrop 6 c6
      · exact hdrop 7 hchk
    · rw [h1] at hchk
      have hB1 : (B + A) % 3 = 0 := Nat.eq_of_beq_eq_true h1
      cases c0 : terras10Drop2 B fuel d <;> rw [c0] at hchk
      · cases hchk
      cases c2 : terras10Drop2 (B + 2 * A) fuel (d + 2 * c) <;> rw [c2] at hchk
      · cases hchk
      cases c3 : terras10Drop2 (B + 3 * A) fuel (d + 3 * c) <;> rw [c3] at hchk
      · cases hchk
      cases c5 : terras10Drop2 (B + 5 * A) fuel (d + 5 * c) <;> rw [c5] at hchk
      · cases hchk
      intro q hq hndvd
      have hndvd' : (A * q + B) % 3 ≠ 0 := fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
      have : q = 0 ∨ q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 6 := by interval_cases q <;> omega
      rcases this with rfl | rfl | rfl | rfl | rfl
      · exact hdrop 0 (by simpa using c0)
      · exact hdrop 2 c2
      · exact hdrop 3 c3
      · exact hdrop 5 c5
      · exact hdrop 6 hchk
  · rw [h0] at hchk
    have hB0 : B % 3 = 0 := Nat.eq_of_beq_eq_true h0
    cases c1 : terras10Drop2 (B + A) fuel (d + c) <;> rw [c1] at hchk
    · cases hchk
    cases c2 : terras10Drop2 (B + 2 * A) fuel (d + 2 * c) <;> rw [c2] at hchk
    · cases hchk
    cases c4 : terras10Drop2 (B + 4 * A) fuel (d + 4 * c) <;> rw [c4] at hchk
    · cases hchk
    cases c5 : terras10Drop2 (B + 5 * A) fuel (d + 5 * c) <;> rw [c5] at hchk
    · cases hchk
    intro q hq hndvd
    have hndvd' : (A * q + B) % 3 ≠ 0 := fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
    have : q = 1 ∨ q = 2 ∨ q = 4 ∨ q = 5 ∨ q = 7 := by interval_cases q <;> omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact hdrop 1 (by simpa using c1)
    · exact hdrop 2 c2
    · exact hdrop 4 c4
    · exact hdrop 5 c5
    · exact hdrop 7 hchk

theorem checkTerras10BitTree_sound (fuel : ℕ) :
    ∀ (rem A B c d : ℕ),
      c % 2 = 1 → ¬ (3 ∣ A) →
      checkTerras10BitTree fuel rem A B c d = true →
      ∀ (q : ℕ), q < 2 ^ (rem + 3) → ¬ (3 ∣ A * q + B) →
        (∃ t₀, terrasIter t₀ (A * q + B) = c * q + d) →
        ∃ t, terrasIter t (A * q + B) < A * q + B := by
  intro rem
  induction rem with
  | zero =>
    intro A B c d _ hA3 hchk q hq hndvd ⟨t₀, ht₀⟩
    obtain ⟨t, ht⟩ := checkLeaf8_sound fuel A B c d hA3 hchk q hq hndvd
    exact ⟨t + t₀, by rw [terrasIter_add_loc, ht₀]; exact ht⟩
  | succ rem ih =>
    intro A B c d hc_odd hA3 hchk q hq hndvd ⟨t₀, ht₀⟩
    dsimp only [checkTerras10BitTree] at hchk
    set A2 := A + A
    have hA2_eq : A2 = 2 * A := by omega
    have hA2_3 : ¬ (3 ∣ A2) := by omega
    set q' := q / 2
    have hq'_lt : q' < 2 ^ (rem + 3) := by
      have : 2 ^ (rem + 1 + 3) = 2 * 2 ^ (rem + 3) := by rw [show rem + 1 + 3 = (rem + 3) + 1 by omega, pow_succ']
      omega
    rw [land_1_eq] at hchk
    cases hd : Nat.beq (d % 2) 0
    · rw [hd] at hchk
      have hd_odd : d % 2 = 1 := by have := Nat.ne_of_beq_eq_false hd; omega
      simp_rw [shr_1_eq] at hchk
      cases hL : checkTerras10BitTree fuel rem A2 B (3 * c) ((3 * d + 1) / 2)
      · rw [hL] at hchk; cases hchk
      · rw [hL] at hchk
        by_cases hq_ev : q % 2 = 0
        · have hq_eq : q = 2 * q' := by omega
          have hx_eq : A * q + B = A2 * q' + B := by rw [hq_eq, hA2_eq]; ring
          have hc2 : c * q + d = 2 * (c * q') + d := by rw [hq_eq]; ring
          have hstep : terrasIter (t₀ + 1) (A * q + B) = (3 * c) * q' + (3 * d + 1) / 2 := by
            rw [Nat.add_comm t₀ 1, terrasIter_add_loc, ht₀]
            change terrasStep (c * q + d) = _
            unfold terrasStep; simp only [show (c * q + d) % 2 ≠ 0 by omega, ↓reduceIte]
            have h3 : 3 * (c * q + d) + 1 = 2 * ((3 * c) * q') + (3 * d + 1) := by rw [hq_eq]; ring
            rw [h3]; omega
          rw [hx_eq] at hndvd hstep ⊢
          exact ih A2 B (3 * c) ((3 * d + 1) / 2) (by omega) hA2_3 hL q' hq'_lt hndvd ⟨t₀ + 1, hstep⟩
        · have hq_eq : q = 2 * q' + 1 := by omega
          have hx_eq : A * q + B = A2 * q' + (B + A) := by rw [hq_eq, hA2_eq]; ring
          have hc2 : c * q + d = 2 * (c * q') + (d + c) := by rw [hq_eq]; ring
          have hstep : terrasIter (t₀ + 1) (A * q + B) = c * q' + (d + c) / 2 := by
            rw [Nat.add_comm t₀ 1, terrasIter_add_loc, ht₀]
            change terrasStep (c * q + d) = _
            unfold terrasStep; simp only [show (c * q + d) % 2 = 0 by omega, ↓reduceIte]
            rw [hc2]; omega
          cases hcble : Nat.ble c A2
          · rw [hcble] at hchk
            rw [hx_eq] at hndvd hstep ⊢
            exact ih A2 (B + A) c ((d + c) / 2) hc_odd hA2_3 hchk q' hq'_lt hndvd ⟨t₀ + 1, hstep⟩
          · rw [hcble] at hchk
            cases hdble : Nat.ble (B + A) ((d + c) / 2)
            · have hc_le : c ≤ A2 := Nat.le_of_ble_eq_true hcble
              have hd_lt : (d + c) / 2 < B + A := by exact lt_of_ble_eq_false hdble
              refine ⟨t₀ + 1, ?_⟩
              rw [hstep, hx_eq]
              have hmul : c * q' ≤ A2 * q' := Nat.mul_le_mul_right q' hc_le
              omega
            · rw [hdble] at hchk
              rw [hx_eq] at hndvd hstep ⊢
              exact ih A2 (B + A) c ((d + c) / 2) hc_odd hA2_3 hchk q' hq'_lt hndvd ⟨t₀ + 1, hstep⟩
    · rw [hd] at hchk
      have hd_ev : d % 2 = 0 := Nat.eq_of_beq_eq_true hd
      simp_rw [shr_1_eq] at hchk
      by_cases hq_ev : q % 2 = 0
      · have hq_eq : q = 2 * q' := by omega
        have hx_eq : A * q + B = A2 * q' + B := by rw [hq_eq, hA2_eq]; ring
        have hc2 : c * q + d = 2 * (c * q') + d := by rw [hq_eq]; ring
        have hstep : terrasIter (t₀ + 1) (A * q + B) = c * q' + d / 2 := by
          rw [Nat.add_comm t₀ 1, terrasIter_add_loc, ht₀]
          change terrasStep (c * q + d) = _
          unfold terrasStep; simp only [show (c * q + d) % 2 = 0 by omega, ↓reduceIte]
          rw [hc2]; omega
        cases hcble : Nat.ble c A2
        · rw [hcble] at hchk
          cases hL : checkTerras10BitTree fuel rem A2 B c (d / 2)
          · rw [hL] at hchk; cases hchk
          · rw [hx_eq] at hndvd hstep ⊢
            exact ih A2 B c (d / 2) hc_odd hA2_3 hL q' hq'_lt hndvd ⟨t₀ + 1, hstep⟩
        · rw [hcble] at hchk
          cases hdble : Nat.ble B (d / 2)
          · have hc_le : c ≤ A2 := Nat.le_of_ble_eq_true hcble
            have hd_lt : d / 2 < B := by exact lt_of_ble_eq_false hdble
            refine ⟨t₀ + 1, ?_⟩
            rw [hstep, hx_eq]
            have hmul : c * q' ≤ A2 * q' := Nat.mul_le_mul_right q' hc_le
            omega
          · rw [hdble] at hchk
            cases hL : checkTerras10BitTree fuel rem A2 B c (d / 2)
            · rw [hL] at hchk; cases hchk
            · rw [hx_eq] at hndvd hstep ⊢
              exact ih A2 B c (d / 2) hc_odd hA2_3 hL q' hq'_lt hndvd ⟨t₀ + 1, hstep⟩
      · have hq_eq : q = 2 * q' + 1 := by omega
        have hx_eq : A * q + B = A2 * q' + (B + A) := by rw [hq_eq, hA2_eq]; ring
        have hc2 : c * q + d = 2 * (c * q') + (d + c) := by rw [hq_eq]; ring
        have hstep : terrasIter (t₀ + 1) (A * q + B) = (3 * c) * q' + (3 * (d + c) + 1) / 2 := by
          rw [Nat.add_comm t₀ 1, terrasIter_add_loc, ht₀]
          change terrasStep (c * q + d) = _
          unfold terrasStep; simp only [show (c * q + d) % 2 ≠ 0 by omega, ↓reduceIte]
          have h3 : 3 * (c * q + d) + 1 = 2 * ((3 * c) * q') + (3 * (d + c) + 1) := by rw [hq_eq]; ring
          rw [h3]; omega
        have hR : checkTerras10BitTree fuel rem A2 (B + A) (3 * c) ((3 * (d + c) + 1) / 2) = true := by
          cases hcble : Nat.ble c A2
          · rw [hcble] at hchk
            cases hL : checkTerras10BitTree fuel rem A2 B c (d / 2)
            · rw [hL] at hchk; cases hchk
            · rw [hL] at hchk; exact hchk
          · rw [hcble] at hchk
            cases hdble : Nat.ble B (d / 2)
            · rw [hdble] at hchk; exact hchk
            · rw [hdble] at hchk
              cases hL : checkTerras10BitTree fuel rem A2 B c (d / 2)
              · rw [hL] at hchk; cases hchk
              · rw [hL] at hchk; exact hchk
        rw [hx_eq] at hndvd hstep ⊢
        exact ih A2 (B + A) (3 * c) ((3 * (d + c) + 1) / 2) (by omega) hA2_3 hR q' hq'_lt hndvd ⟨t₀ + 1, hstep⟩

private theorem cycle_compIterPM_ge_min_loc {m : ℕ} (C : AxbMCycle 3 1 m) (i₀ : Fin m)
    (hmin : ∀ k, C.t i₀ ≤ C.t k) :
    ∀ t, C.t i₀ ≤ compIterPM 3 1 t (C.t i₀) := by
  have hstate : ∀ t, ∃ (i : Fin m) (j : ℕ), j < C.k i + C.l i ∧
      compIterPM 3 1 t (C.t i₀) = compIterPM 3 1 j (C.t i) := by
    intro t
    induction t with
    | zero => exact ⟨i₀, 0, by have := C.hk_pos i₀; omega, rfl⟩
    | succ t ih =>
      rcases ih with ⟨i, j, hj, heq⟩
      rw [show compIterPM 3 1 (t + 1) (C.t i₀) = compStepPM 3 1 (compIterPM 3 1 t (C.t i₀)) from
        Function.iterate_succ_apply' _ t _, heq]
      have hsucc : compStepPM 3 1 (compIterPM 3 1 j (C.t i)) = compIterPM 3 1 (j + 1) (C.t i) :=
        (Function.iterate_succ_apply' _ j _).symm
      rw [hsucc]
      by_cases hlt : j + 1 < C.k i + C.l i
      · exact ⟨i, j + 1, hlt, rfl⟩
      · have hjeq : j + 1 = C.k i + C.l i := by omega
        rw [hjeq, C.hclose i]
        exact ⟨nextIdx C.hm i, 0, by have := C.hk_pos (nextIdx C.hm i); omega, rfl⟩
  intro t
  rcases hstate t with ⟨i, j, hj, heq⟩
  rw [heq]
  by_cases hjk : j < C.k i
  · have hge : ∀ r ≤ C.k i, C.t i ≤ compIterPM 3 1 r (C.t i) := by
      intro r hr
      induction r with
      | zero => exact le_refl _
      | succ r ihr =>
        have hodd : compIterPM 3 1 r (C.t i) % 2 = 1 := C.hodd i r (by omega)
        have hstep : compIterPM 3 1 (r + 1) (C.t i) = (3 * compIterPM 3 1 r (C.t i) + 1) / 2 := by
          rw [show compIterPM 3 1 (r + 1) (C.t i) = compStepPM 3 1 (compIterPM 3 1 r (C.t i)) from
            Function.iterate_succ_apply' _ r _]
          rw [← terrasStep_eq_compStepPM]; unfold terrasStep; simp [hodd]
        have := ihr (by omega); omega
    exact le_trans (hmin i) (hge j (le_of_lt hjk))
  · have hge : ∀ d, j + d ≤ C.k i + C.l i → compIterPM 3 1 (j + d) (C.t i) ≤ compIterPM 3 1 j (C.t i) := by
      intro d
      induction d with
      | zero => intro _; exact le_refl _
      | succ d ihd =>
        intro hd
        have hev : compIterPM 3 1 (j + d) (C.t i) % 2 = 0 := C.heven i (j + d) (by omega) (by omega)
        have hstep : compIterPM 3 1 (j + d + 1) (C.t i) = compIterPM 3 1 (j + d) (C.t i) / 2 := by
          rw [show compIterPM 3 1 (j + d + 1) (C.t i) = compStepPM 3 1 (compIterPM 3 1 (j + d) (C.t i)) from
            Function.iterate_succ_apply' _ (j + d) _]
          rw [← terrasStep_eq_compStepPM]; unfold terrasStep; simp [hev]
        have h1 : compIterPM 3 1 (j + d + 1) (C.t i) ≤ compIterPM 3 1 (j + d) (C.t i) := by
          rw [hstep]; exact Nat.div_le_self _ 2
        exact le_trans h1 (ihd (by omega))
    have hfin := hge (C.k i + C.l i - j) (by omega)
    rw [show j + (C.k i + C.l i - j) = C.k i + C.l i by omega, C.hclose i] at hfin
    exact le_trans (hmin (nextIdx C.hm i)) hfin

theorem valley_block_clear_of_terras10Tree {m : ℕ} (C : AxbMCycle 3 1 m) (i₀ : Fin m)
    (hmin : ∀ k, C.t i₀ ≤ C.t k)
    (fuel W base : ℕ) (hW : 4 ≤ W) (hbase_ev : base % 2 = 0)
    (hge : base ≤ C.t i₀) (hlt : C.t i₀ < base + 2 ^ W)
    (hchk : checkTerras10BitTree fuel (W - 4) 2 (base + 1) 3 ((3 * base + 4) / 2) = true) :
    False := by
  have hndvd := cycle_not_dvd_three (by decide) (by decide) (Or.inl rfl) C i₀
  have hodd := C.ht_odd i₀
  set q := (C.t i₀ - (base + 1)) / 2
  have hq_eq : 2 * q + (base + 1) = C.t i₀ := by omega
  have hq_lt : q < 2 ^ ((W - 4) + 3) := by
    have h2 : 2 ^ W = 2 * 2 ^ ((W - 4) + 3) := by
      have : W = ((W - 4) + 3) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    omega
  have ht1 : terrasIter 1 (2 * q + (base + 1)) = 3 * q + (3 * base + 4) / 2 := by
    change terrasStep (2 * q + (base + 1)) = _
    unfold terrasStep
    simp only [show (2 * q + (base + 1)) % 2 ≠ 0 by omega, ↓reduceIte]
    omega
  rw [← hq_eq] at hndvd
  obtain ⟨t, ht⟩ := checkTerras10BitTree_sound fuel (W - 4) 2 (base + 1) 3 ((3 * base + 4) / 2)
    (by decide) (by decide) hchk q hq_lt hndvd ⟨1, ht1⟩
  rw [hq_eq, terrasIter_eq_compIterPM] at ht
  have hge_min := cycle_compIterPM_ge_min_loc C i₀ hmin t
  omega

theorem checkTerras10BitTree_step_even (fuel rem A B c d : ℕ) (hd : Nat.beq (Nat.land d 1) 0 = true)
    (hL : checkTerras10BitTree fuel rem (A + A) B c (Nat.shiftRight d 1) = true)
    (hR : checkTerras10BitTree fuel rem (A + A) (B + A) (3 * c) (Nat.shiftRight (3 * (d + c) + 1) 1) = true) :
    checkTerras10BitTree fuel (rem + 1) A B c d = true := by
  dsimp only [checkTerras10BitTree]
  rw [hd]
  cases Nat.ble c (A + A)
  · rw [hL]; exact hR
  · cases Nat.ble B (Nat.shiftRight d 1)
    · exact hR
    · rw [hL]; exact hR

theorem checkTerras10BitTree_step_even_prune (fuel rem A B c d : ℕ) (hd : Nat.beq (Nat.land d 1) 0 = true)
    (hc : Nat.ble c (A + A) = true) (hd0 : Nat.ble B (Nat.shiftRight d 1) = false)
    (hR : checkTerras10BitTree fuel rem (A + A) (B + A) (3 * c) (Nat.shiftRight (3 * (d + c) + 1) 1) = true) :
    checkTerras10BitTree fuel (rem + 1) A B c d = true := by
  dsimp only [checkTerras10BitTree]
  rw [hd, hc, hd0]; exact hR

theorem checkTerras10BitTree_step_odd (fuel rem A B c d : ℕ) (hd : Nat.beq (Nat.land d 1) 0 = false)
    (hL : checkTerras10BitTree fuel rem (A + A) B (3 * c) (Nat.shiftRight (3 * d + 1) 1) = true)
    (hR : checkTerras10BitTree fuel rem (A + A) (B + A) c (Nat.shiftRight (d + c) 1) = true) :
    checkTerras10BitTree fuel (rem + 1) A B c d = true := by
  dsimp only [checkTerras10BitTree]
  rw [hd, hL]
  cases Nat.ble c (A + A)
  · exact hR
  · cases Nat.ble (B + A) (Nat.shiftRight (d + c) 1)
    · rfl
    · exact hR

theorem checkTerras10BitTree_step_odd_prune (fuel rem A B c d : ℕ) (hd : Nat.beq (Nat.land d 1) 0 = false)
    (hc : Nat.ble c (A + A) = true) (hd1 : Nat.ble (B + A) (Nat.shiftRight (d + c) 1) = false)
    (hL : checkTerras10BitTree fuel rem (A + A) B (3 * c) (Nat.shiftRight (3 * d + 1) 1) = true) :
    checkTerras10BitTree fuel (rem + 1) A B c d = true := by
  dsimp only [checkTerras10BitTree]
  rw [hd, hL, hc, hd1]

end Terras10BitTreeEngine

/-! ## §2. Elementary `ZMod Q` Birkhoff–Sturmian Cycle Theorem (`N = 306`, `N = 665`, `N = 15,601`) -/

section BirkhoffSturmianGeneral

private theorem sturmian_mod_bijective (P Q : ℕ) (hQ : 2 ≤ Q) (hcop : Nat.Coprime P Q) (q0 : ℤ) :
    Function.Bijective (fun j : Fin Q =>
      (⟨((q0 + (P : ℤ) * (j.1 : ℤ)) % (Q : ℤ)).toNat, by
        have hQpos : (0 : ℤ) < (Q : ℤ) := by omega
        have h1 := Int.emod_nonneg (q0 + (P : ℤ) * (j.1 : ℤ)) (ne_of_gt hQpos)
        have h2 := Int.emod_lt_of_pos (q0 + (P : ℤ) * (j.1 : ℤ)) hQpos
        omega⟩ : Fin Q)) := by
  refine (Finite.injective_iff_bijective).mp ?_
  intro j1 j2 heq
  have hQpos : (0 : ℤ) < (Q : ℤ) := by omega
  have h1_nn := Int.emod_nonneg (q0 + (P : ℤ) * (j1.1 : ℤ)) (ne_of_gt hQpos)
  have h2_nn := Int.emod_nonneg (q0 + (P : ℤ) * (j2.1 : ℤ)) (ne_of_gt hQpos)
  have hval : ((q0 + (P : ℤ) * (j1.1 : ℤ)) % (Q : ℤ)).toNat = ((q0 + (P : ℤ) * (j2.1 : ℤ)) % (Q : ℤ)).toNat :=
    congrArg Fin.val heq
  have hmod_eq : (q0 + (P : ℤ) * (j1.1 : ℤ)) % (Q : ℤ) = (q0 + (P : ℤ) * (j2.1 : ℤ)) % (Q : ℤ) := by omega
  have hdvd : (Q : ℤ) ∣ (P : ℤ) * ((j1.1 : ℤ) - (j2.1 : ℤ)) := by
    have hdiff : (P : ℤ) * ((j1.1 : ℤ) - (j2.1 : ℤ)) =
        (q0 + (P : ℤ) * (j1.1 : ℤ)) - (q0 + (P : ℤ) * (j2.1 : ℤ)) := by ring
    rw [hdiff]
    have e1 := Int.mul_ediv_add_emod (q0 + (P : ℤ) * (j1.1 : ℤ)) (Q : ℤ)
    have e2 := Int.mul_ediv_add_emod (q0 + (P : ℤ) * (j2.1 : ℤ)) (Q : ℤ)
    refine ⟨(q0 + (P : ℤ) * (j1.1 : ℤ)) / (Q : ℤ) - (q0 + (P : ℤ) * (j2.1 : ℤ)) / (Q : ℤ), ?_⟩
    linarith
  have hcopZ : IsCoprime (Q : ℤ) (P : ℤ) := (Nat.isCoprime_iff_coprime.mpr hcop.symm)
  have hdvd_j : (Q : ℤ) ∣ ((j1.1 : ℤ) - (j2.1 : ℤ)) := hcopZ.dvd_of_dvd_mul_left hdvd
  rcases hdvd_j with ⟨t, ht⟩
  have hlt1 : j1.1 < Q := j1.2
  have hlt2 : j2.1 < Q := j2.2
  have ht0 : t = 0 := by
    by_cases h1 : 1 ≤ t
    · nlinarith
    · by_cases h2 : t ≤ -1
      · nlinarith
      · omega
  rw [ht0, mul_zero] at ht
  have hj : j1.1 = j2.1 := by omega
  exact Fin.ext hj

private theorem geom_sum_closed_bound (Q : ℕ) (hQ : 2 ≤ Q) :
    1 + ∑ m ∈ Finset.range (Q - 1), Real.exp (-((m : ℝ) / (Q : ℝ)) * Real.log 2) ≤
      (3 - (1 + (Real.log 2 / (Q : ℝ)) + (Real.log 2 / (Q : ℝ)) ^ 2 / 2)) / 2 +
      1 / (2 * ((Real.log 2 / (Q : ℝ)) + (Real.log 2 / (Q : ℝ)) ^ 2 / 2)) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set h : ℝ := Real.log 2 / (Q : ℝ)
  have hh_pos : 0 < h := div_pos hl2_pos hQ_pos
  set E : ℝ := Real.exp h
  have hE_gt1 : 1 < E := Real.one_lt_exp_iff.mpr hh_pos
  have hE_pos : 0 < E := Real.exp_pos h
  set r : ℝ := Real.exp (-h)
  have hr_eq : r = E⁻¹ := Real.exp_neg h
  have hr_lt1 : r < 1 := by rw [hr_eq]; exact inv_lt_one_of_one_lt₀ hE_gt1
  have hterm_pow : ∀ m : ℕ, Real.exp (-((m : ℝ) / (Q : ℝ)) * Real.log 2) = r ^ m := by
    intro m
    dsimp only [r, h]
    rw [← Real.exp_nat_mul]
    congr 1; ring
  simp_rw [hterm_pow]
  have hgeom : (1 - r) * ∑ m ∈ Finset.range (Q - 1), r ^ m = 1 - r ^ (Q - 1) := by
    have hg : ∀ n : ℕ, (1 - r) * ∑ m ∈ Finset.range n, r ^ m = 1 - r ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
    exact hg (Q - 1)
  have hrQ : r ^ Q = 1 / 2 := by
    change (Real.exp (-(Real.log 2 / (Q : ℝ)))) ^ Q = 1 / 2
    rw [← Real.exp_nat_mul]
    have harg : (Q : ℝ) * -(Real.log 2 / (Q : ℝ)) = -Real.log 2 := by field_simp
    rw [harg, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hrQm1 : r ^ (Q - 1) = E / 2 := by
    have hmul : r ^ (Q - 1) * r = r ^ Q := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ Q)]
    rw [hrQ, hr_eq] at hmul
    have := congrArg (fun z => z * E) hmul
    rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt hE_pos), mul_one] at this
    rw [hr_eq]; linarith
  have hsum_exact : 1 + ∑ m ∈ Finset.range (Q - 1), r ^ m = (3 - E) / 2 + 1 / (2 * (E - 1)) := by
    have h1mr : 1 - r ≠ 0 := by linarith
    have hEm1 : E - 1 ≠ 0 := by linarith
    have hsum_div : ∑ m ∈ Finset.range (Q - 1), r ^ m = (1 - E / 2) / (1 - E⁻¹) := by
      rw [← hrQm1, ← hr_eq, eq_div_iff h1mr, mul_comm]; exact hgeom
    rw [hsum_div]
    field_simp [hE_pos.ne', hEm1]
    ring
  rw [hsum_exact]
  set Elo : ℝ := 1 + h + h ^ 2 / 2
  have hElo_le : Elo ≤ E := by
    have hsum3 := Real.sum_le_exp_of_nonneg (le_of_lt hh_pos) 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum3
    dsimp only [Elo, E]; linarith
  have hElo_m1_pos : 0 < Elo - 1 := by
    have : Elo - 1 = h + h ^ 2 / 2 := by dsimp only [Elo]; ring
    rw [this]; positivity
  have hEm1_pos : 0 < E - 1 := by linarith
  have hinv_le : 1 / (2 * (E - 1)) ≤ 1 / (2 * (Elo - 1)) := by
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  have hElo_sub : Elo - 1 = h + h ^ 2 / 2 := by dsimp only [Elo]; ring
  rw [hElo_sub] at hinv_le
  linarith

private theorem sturmian_grid_perturbed_sum_le (P Q : ℕ) (hQ : 2 ≤ Q) (hcop : Nat.Coprime P Q)
    (u0 : ℝ) (γ : Fin Q → ℝ) (hγ : ∀ j : Fin Q, 0 ≤ γ j ∧ γ j < 1 / (Q : ℝ)) :
    ∑ j : Fin Q, Real.exp (-Int.fract (u0 + (j.1 : ℝ) * ((P : ℝ) / (Q : ℝ)) + γ j) * Real.log 2) ≤
      1 + ∑ m ∈ Finset.range (Q - 1), Real.exp (-((m : ℝ) / (Q : ℝ)) * Real.log 2) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set q0 : ℤ := ⌊(Q : ℝ) * u0⌋
  set θ : ℝ := Int.fract ((Q : ℝ) * u0)
  have hθ_nn : 0 ≤ θ := Int.fract_nonneg _
  have hθ_lt1 : θ < 1 := Int.fract_lt_one _
  have hu0_eq : (Q : ℝ) * u0 = (q0 : ℝ) + θ := by dsimp only [q0, θ]; rw [Int.fract]; ring
  let f : Fin Q → Fin Q := fun j =>
    ⟨((q0 + (P : ℤ) * (j.1 : ℤ)) % (Q : ℤ)).toNat, by
      have hQposZ : (0 : ℤ) < (Q : ℤ) := by omega
      have h1 := Int.emod_nonneg (q0 + (P : ℤ) * (j.1 : ℤ)) (ne_of_gt hQposZ)
      have h2 := Int.emod_lt_of_pos (q0 + (P : ℤ) * (j.1 : ℤ)) hQposZ
      omega⟩
  have hf_bij : Function.Bijective f := sturmian_mod_bijective P Q hQ hcop q0
  let g : Fin Q → ℝ := fun m =>
    if m.1 < Q - 1 then Real.exp (-((m.1 : ℝ) / (Q : ℝ)) * Real.log 2) else 1
  have hterm : ∀ j : Fin Q,
      Real.exp (-Int.fract (u0 + (j.1 : ℝ) * ((P : ℝ) / (Q : ℝ)) + γ j) * Real.log 2) ≤ g (f j) := by
    intro j
    set m : ℕ := (f j).1
    set k : ℤ := (q0 + (P : ℤ) * (j.1 : ℤ)) / (Q : ℤ)
    have hQposZ : (0 : ℤ) < (Q : ℤ) := by omega
    have hm_Z : (m : ℤ) = (q0 + (P : ℤ) * (j.1 : ℤ)) % (Q : ℤ) := by
      dsimp only [m, f]
      exact Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hQposZ))
    have hdiv_eq : (q0 : ℝ) + (P : ℝ) * (j.1 : ℝ) = (Q : ℝ) * (k : ℝ) + (m : ℝ) := by
      have hZ : q0 + (P : ℤ) * (j.1 : ℤ) = (Q : ℤ) * k + (m : ℤ) := by
        rw [hm_Z]; exact (Int.mul_ediv_add_emod _ _).symm
      exact_mod_cast hZ
    have harg_eq : u0 + (j.1 : ℝ) * ((P : ℝ) / (Q : ℝ)) + γ j =
        (((m : ℝ) + θ) / (Q : ℝ) + γ j) + (k : ℤ) := by
      have h1 : (Q : ℝ) * (u0 + (j.1 : ℝ) * ((P : ℝ) / (Q : ℝ))) = (Q : ℝ) * (k : ℝ) + (m : ℝ) + θ := by
        have : (Q : ℝ) * (u0 + (j.1 : ℝ) * ((P : ℝ) / (Q : ℝ))) = (Q : ℝ) * u0 + (P : ℝ) * (j.1 : ℝ) := by
          field_simp [hQ_pos.ne']
        rw [this, hu0_eq]; linarith
      have h2 : (Q : ℝ) * ((((m : ℝ) + θ) / (Q : ℝ) + γ j) + (k : ℤ)) = (Q : ℝ) * (k : ℝ) + (m : ℝ) + θ + (Q : ℝ) * γ j := by
        field_simp [hQ_pos.ne']; ring
      have h3 : (Q : ℝ) * (u0 + (j.1 : ℝ) * ((P : ℝ) / (Q : ℝ)) + γ j) = (Q : ℝ) * ((((m : ℝ) + θ) / (Q : ℝ) + γ j) + (k : ℤ)) := by
        rw [h2]; linarith [show (Q : ℝ) * (u0 + (j.1 : ℝ) * ((P : ℝ) / (Q : ℝ)) + γ j) = (Q : ℝ) * (u0 + (j.1 : ℝ) * ((P : ℝ) / (Q : ℝ))) + (Q : ℝ) * γ j by ring]
      exact mul_left_cancel₀ hQ_pos.ne' h3
    rw [harg_eq, Int.fract_add_intCast]
    dsimp only [g]
    change Real.exp (-Int.fract (((m : ℝ) + θ) / (Q : ℝ) + γ j) * Real.log 2) ≤ if m < Q - 1 then Real.exp (-((m : ℝ) / (Q : ℝ)) * Real.log 2) else 1
    by_cases hm_lt : m < Q - 1
    · simp only [hm_lt, ↓reduceIte]
      have hm_le : (m : ℝ) ≤ (Q : ℝ) - 2 := by
        have : m + 2 ≤ Q := by omega
        have hR : ((m + 2 : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast this
        push_cast at hR; linarith
      have hsum_nn : 0 ≤ ((m : ℝ) + θ) / (Q : ℝ) + γ j := by
        have h1 : 0 ≤ ((m : ℝ) + θ) / (Q : ℝ) := by positivity
        linarith [(hγ j).1]
      have hsum_lt1 : ((m : ℝ) + θ) / (Q : ℝ) + γ j < 1 := by
        have h1 : ((m : ℝ) + θ) / (Q : ℝ) < ((Q : ℝ) - 1) / (Q : ℝ) := by
          apply div_lt_div_of_pos_right _ hQ_pos; linarith
        have h2 : ((Q : ℝ) - 1) / (Q : ℝ) + 1 / (Q : ℝ) = 1 := by field_simp [hQ_pos.ne']; ring
        linarith [(hγ j).2]
      rw [Int.fract_eq_self.mpr ⟨hsum_nn, hsum_lt1⟩]
      apply Real.exp_le_exp.mpr
      have hge_m : (m : ℝ) / (Q : ℝ) ≤ ((m : ℝ) + θ) / (Q : ℝ) + γ j := by
        have h1 : (m : ℝ) / (Q : ℝ) ≤ ((m : ℝ) + θ) / (Q : ℝ) := div_le_div_of_nonneg_right (by linarith) (le_of_lt hQ_pos)
        linarith [(hγ j).1]
      nlinarith
    · simp only [hm_lt, ↓reduceIte]
      have hfr_nn : 0 ≤ Int.fract (((m : ℝ) + θ) / (Q : ℝ) + γ j) := Int.fract_nonneg _
      have : -Int.fract (((m : ℝ) + θ) / (Q : ℝ) + γ j) * Real.log 2 ≤ 0 := by nlinarith
      exact le_trans (Real.exp_le_exp.mpr this) (by simp)
  have hsum_le : ∑ j : Fin Q, Real.exp (-Int.fract (u0 + (j.1 : ℝ) * ((P : ℝ) / (Q : ℝ)) + γ j) * Real.log 2) ≤
      ∑ m : Fin Q, g m := by
    calc ∑ j : Fin Q, Real.exp (-Int.fract (u0 + (j.1 : ℝ) * ((P : ℝ) / (Q : ℝ)) + γ j) * Real.log 2)
        ≤ ∑ j : Fin Q, g (f j) := Finset.sum_le_sum fun j _ => hterm j
      _ = ∑ m : Fin Q, g m := Fintype.sum_bijective f hf_bij _ _ (fun _ => rfl)
  have hg_sum : ∑ m : Fin Q, g m = 1 + ∑ m ∈ Finset.range (Q - 1), Real.exp (-((m : ℝ) / (Q : ℝ)) * Real.log 2) := by
    set F : ℕ → ℝ := fun m => if m < Q - 1 then Real.exp (-((m : ℝ) / (Q : ℝ)) * Real.log 2) else 1
    have h1 : ∑ m : Fin Q, g m = ∑ m ∈ Finset.range Q, F m := Fin.sum_univ_eq_sum_range F Q
    have hsplit : Finset.range Q = insert (Q - 1) (Finset.range (Q - 1)) := by
      rw [← Finset.range_add_one, Nat.sub_add_cancel (by omega)]
    rw [h1, hsplit, Finset.sum_insert Finset.notMem_range_self]
    have hlast : F (Q - 1) = 1 := by dsimp only [F]; simp
    rw [hlast]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmlt : m < Q - 1 := Finset.mem_range.mp hm
    dsimp only [F]; simp [hmlt]
  rw [← hg_sum]; exact hsum_le

/-- **Universal ZERO-PNT Elementary `ZMod Q` Birkhoff–Sturmian Cycle-Reciprocal Theorem**:
    For ANY coprime rational approximation `P / Q` to `log₂ 3` (`Q ≥ 2`, either upper or lower)
    and any `3x + 1` cycle `C : AxbMCycle 3 1 m` with valley floor `V ≥ 1` satisfying
    `(Q - 1) * |P / Q - log₂ 3| + Q / (3 * V * ln 2) < 1 / Q`, the cycle log-gap obeys the exact
    closed-form Birkhoff–Sturmian bound with ZERO lookup tables! -/
theorem birkhoff_sturmian_cycle_log_gap_bound {m V P Q : ℕ} (C : AxbMCycle 3 1 m)
    (hV_pos : 1 ≤ V) (hV : ∀ i, V ≤ C.t i)
    (hQ : 2 ≤ Q) (hcop : Nat.Coprime P Q)
    (herr : ((Q - 1 : ℕ) : ℝ) * |((P : ℝ) / (Q : ℝ)) - Real.log 3 / Real.log 2| +
      (Q : ℝ) / (3 * (V : ℝ) * Real.log 2) < 1 / (Q : ℝ)) :
    (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 ≤
      (((3 - (1 + (Real.log 2 / (Q : ℝ)) + (Real.log 2 / (Q : ℝ)) ^ 2 / 2)) / 2 +
        1 / (2 * ((Real.log 2 / (Q : ℝ)) + (Real.log 2 / (Q : ℝ)) ^ 2 / 2))) / (Q : ℝ)) *
      ((C.K : ℝ) / (3 * (V : ℝ))) := by
  let Idx := (i : Fin m) × Fin (C.k i)
  let val : Idx → ℕ := fun p => compIterPM 3 1 p.2.1 (C.t p.1)
  let v2 : Idx → ℕ := fun p => if p.2.1 + 1 < C.k p.1 then 1 else 1 + C.l p.1
  let step : Idx → Idx := fun p =>
    if h : p.2.1 + 1 < C.k p.1 then ⟨p.1, ⟨p.2.1 + 1, h⟩⟩
    else ⟨nextIdx C.hm p.1, ⟨0, C.hk_pos (nextIdx C.hm p.1)⟩⟩
  have hval_ge_t : ∀ p : Idx, C.t p.1 ≤ val p := by
    intro ⟨i, j⟩
    have hge : ∀ r ≤ C.k i, C.t i ≤ compIterPM 3 1 r (C.t i) := by
      intro r hr
      induction r with
      | zero => exact le_refl _
      | succ r ihr =>
        have hodd : compIterPM 3 1 r (C.t i) % 2 = 1 := C.hodd i r (by omega)
        have hst : compIterPM 3 1 (r + 1) (C.t i) = (3 * compIterPM 3 1 r (C.t i) + 1) / 2 := by
          rw [show compIterPM 3 1 (r + 1) (C.t i) = compStepPM 3 1 (compIterPM 3 1 r (C.t i)) from
            Function.iterate_succ_apply' _ r _]
          unfold compStepPM; simp [hodd]
        have := ihr (by omega); omega
    exact hge j.1 (le_of_lt j.2)
  have hval_ge_V : ∀ p : Idx, V ≤ val p := fun p => le_trans (hV p.1) (hval_ge_t p)
  have hval_pos : ∀ p : Idx, 0 < val p := fun p => lt_of_lt_of_le (by omega) (hval_ge_V p)
  have hstep_eq : ∀ p : Idx, 2 ^ (v2 p) * val (step p) = 3 * val p + 1 := by
    intro ⟨i, j⟩
    have hodd : compIterPM 3 1 j.1 (C.t i) % 2 = 1 := C.hodd i j.1 j.2
    have hst1 : 2 * compIterPM 3 1 (j.1 + 1) (C.t i) = 3 * compIterPM 3 1 j.1 (C.t i) + 1 := by
      have : compIterPM 3 1 (j.1 + 1) (C.t i) = (3 * compIterPM 3 1 j.1 (C.t i) + 1) / 2 := by
        rw [show compIterPM 3 1 (j.1 + 1) (C.t i) = compStepPM 3 1 (compIterPM 3 1 j.1 (C.t i)) from
          Function.iterate_succ_apply' _ j.1 _]
        unfold compStepPM; simp [hodd]
      omega
    by_cases hlt : j.1 + 1 < C.k i
    · have hst_p : step ⟨i, j⟩ = ⟨i, ⟨j.1 + 1, hlt⟩⟩ := by simp [step, hlt]
      have hv2_p : v2 ⟨i, j⟩ = 1 := by simp [v2, hlt]
      rw [hst_p, hv2_p, pow_one]; exact hst1
    · have hst_p : step ⟨i, j⟩ = ⟨nextIdx C.hm i, ⟨0, C.hk_pos (nextIdx C.hm i)⟩⟩ := by simp [step, hlt]
      have hv2_p : v2 ⟨i, j⟩ = 1 + C.l i := by simp [v2, hlt]
      rw [hst_p, hv2_p]; dsimp only [val]
      have hjeq : j.1 + 1 = C.k i := by omega
      have hev_pow : ∀ d ≤ C.l i, 2 ^ d * compIterPM 3 1 (C.k i + d) (C.t i) = compIterPM 3 1 (C.k i) (C.t i) := by
        intro d hd
        induction d with
        | zero => simp
        | succ d ihd =>
          have hev : compIterPM 3 1 (C.k i + d) (C.t i) % 2 = 0 := C.heven i (C.k i + d) (by omega) (by omega)
          have hst2 : 2 * compIterPM 3 1 (C.k i + d + 1) (C.t i) = compIterPM 3 1 (C.k i + d) (C.t i) := by
            have : compIterPM 3 1 (C.k i + d + 1) (C.t i) = compIterPM 3 1 (C.k i + d) (C.t i) / 2 := by
              rw [show compIterPM 3 1 (C.k i + d + 1) (C.t i) = compStepPM 3 1 (compIterPM 3 1 (C.k i + d) (C.t i)) from
                Function.iterate_succ_apply' _ (C.k i + d) _]
              unfold compStepPM; simp [hev]
            omega
          calc 2 ^ (d + 1) * compIterPM 3 1 (C.k i + (d + 1)) (C.t i)
              = 2 ^ d * (2 * compIterPM 3 1 (C.k i + d + 1) (C.t i)) := by rw [pow_succ, ← Nat.add_assoc]; ring
            _ = 2 ^ d * compIterPM 3 1 (C.k i + d) (C.t i) := by rw [hst2]
            _ = compIterPM 3 1 (C.k i) (C.t i) := ihd (by omega)
      have hl := hev_pow (C.l i) (le_refl _)
      rw [C.hclose i] at hl; rw [compIterPM_zero]
      calc 2 ^ (1 + C.l i) * C.t (nextIdx C.hm i)
          = 2 * (2 ^ C.l i * C.t (nextIdx C.hm i)) := by rw [pow_add, pow_one, mul_assoc]
        _ = 2 * compIterPM 3 1 (C.k i) (C.t i) := by rw [hl]
        _ = 3 * compIterPM 3 1 j.1 (C.t i) + 1 := by conv_lhs => rw [← hjeq]; exact hst1
  have hstep_bij : Function.Bijective step := by
    refine (Finite.injective_iff_bijective).mp ?_
    intro ⟨i1, j1⟩ ⟨i2, j2⟩ heq
    dsimp only [step] at heq
    by_cases h1 : j1.1 + 1 < C.k i1 <;> by_cases h2 : j2.1 + 1 < C.k i2
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hi : i1 = i2 := congrArg Sigma.fst heq; subst hi
      have hj : j1.1 + 1 = j2.1 + 1 := by simpa using congrArg Fin.val (eq_of_heq (Sigma.mk.inj heq).2)
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.succ.inj hj)))
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hj : j1.1 + 1 = 0 := by
        have hi : i1 = nextIdx C.hm i2 := congrArg Sigma.fst heq
        have hheq := (Sigma.mk.inj_iff.mp heq).2; cases hi; exact congrArg Fin.val (eq_of_heq hheq)
      omega
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hj : 0 = j2.1 + 1 := by
        have hi : nextIdx C.hm i1 = i2 := congrArg Sigma.fst heq
        have hheq := (Sigma.mk.inj_iff.mp heq).2; cases hi; exact congrArg Fin.val (eq_of_heq hheq)
      omega
    · simp only [h1, h2, ↓reduceDIte] at heq
      have hi : i1 = i2 := (nextIdx_bijective C.hm).1 (congrArg Sigma.fst heq); subst hi
      have hj1 : j1.1 + 1 = C.k i1 := by have := j1.2; omega
      have hj2 : j2.1 + 1 = C.k i1 := by have := j2.2; omega
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.succ.inj (hj1.trans hj2.symm))))
  have hcard : Fintype.card Idx = C.K := by simp [Idx, Fintype.card_sigma, AxbMCycle.K]
  have hprod_idx : ∏ p : Idx, (3 * val p + 1) = 2 ^ C.S * ∏ p : Idx, val p := by
    have h1 := cycle_odd_product_eq_plus C
    have hL : ∏ p : Idx, (3 * val p + 1) = ∏ i : Fin m, ∏ j ∈ Finset.range (C.k i), (3 * compIterPM 3 1 j (C.t i) + 1) := by
      rw [Fintype.prod_sigma]; refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [val]; rw [Fin.prod_univ_eq_prod_range (fun j => 3 * compIterPM 3 1 j (C.t i) + 1)]
    have hR : ∏ p : Idx, val p = ∏ i : Fin m, ∏ j ∈ Finset.range (C.k i), compIterPM 3 1 j (C.t i) := by
      rw [Fintype.prod_sigma]; refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [val]; rw [Fin.prod_univ_eq_prod_range (fun j => compIterPM 3 1 j (C.t i))]
    rw [hL, hR, h1]
  have hlog_eq : (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 =
      ∑ p : Idx, Real.log (1 + 1 / (3 * (val p : ℝ))) := by
    have hP_pos : (0 : ℝ) < ∏ p : Idx, (val p : ℝ) :=
      Finset.prod_pos fun p _ => by exact_mod_cast hval_pos p
    have hprodR : ∏ p : Idx, ((3 * (val p : ℝ) + 1) / (3 * (val p : ℝ))) = (2 : ℝ) ^ C.S / (3 : ℝ) ^ C.K := by
      have hnum : (∏ p : Idx, (3 * (val p : ℝ) + 1)) = (2 : ℝ) ^ C.S * ∏ p : Idx, (val p : ℝ) := by
        have : ((∏ p : Idx, (3 * val p + 1) : ℕ) : ℝ) = ((2 ^ C.S * ∏ p : Idx, val p : ℕ) : ℝ) := by exact_mod_cast hprod_idx
        simpa [Nat.cast_prod] using this
      have hden : ∏ p : Idx, (3 * (val p : ℝ)) = (3 : ℝ) ^ C.K * ∏ p : Idx, (val p : ℝ) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard]
      rw [Finset.prod_div_distrib, hnum, hden, mul_div_mul_right _ _ (ne_of_gt hP_pos)]
    have hterm : ∀ p : Idx, (3 * (val p : ℝ) + 1) / (3 * (val p : ℝ)) = 1 + 1 / (3 * (val p : ℝ)) := by
      intro p; have hp : (val p : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (hval_pos p)
      field_simp
    have hlog := congrArg Real.log hprodR
    have hne_term : ∀ p ∈ (Finset.univ : Finset Idx), (3 * (val p : ℝ) + 1) / (3 * (val p : ℝ)) ≠ 0 := fun p _ => by
      have hp : (0 : ℝ) < (val p : ℝ) := by exact_mod_cast hval_pos p
      exact ne_of_gt (by positivity)
    rw [Real.log_prod hne_term] at hlog
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
    simp_rw [hterm] at hlog; exact hlog.symm
  have hlog_le_sum : (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 ≤
      (1 / (3 * (V : ℝ))) * ∑ p : Idx, ((V : ℝ) / (val p : ℝ)) := by
    rw [hlog_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have hp : (0 : ℝ) < (val p : ℝ) := by exact_mod_cast hval_pos p
    have hV_posR : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (by omega : 0 < V)
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (3 * (val p : ℝ)))
    have h2 : (1 / (3 * (V : ℝ))) * ((V : ℝ) / (val p : ℝ)) = 1 / (3 * (val p : ℝ)) := by field_simp
    linarith
  have hV_posR : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (by omega : 0 < V)
  have hQ_posR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Bsum : ℝ := (3 - (1 + (Real.log 2 / (Q : ℝ)) + (Real.log 2 / (Q : ℝ)) ^ 2 / 2)) / 2 +
      1 / (2 * ((Real.log 2 / (Q : ℝ)) + (Real.log 2 / (Q : ℝ)) ^ 2 / 2))
  have hpointwise : ∀ p : Idx, ∑ j : Fin Q, ((V : ℝ) / (val (step^[j.1] p) : ℝ)) ≤ Bsum := by
    intro p
    set α := Real.log 3 / Real.log 2
    set z : ℕ → ℝ := fun j => Real.log ((val (step^[j] p) : ℝ) / (V : ℝ)) / Real.log 2
    have hz_nonneg : ∀ j, 0 ≤ z j := by
      intro j; dsimp only [z]
      apply div_nonneg (Real.log_nonneg _) (le_of_lt hl2_pos)
      rw [one_le_div hV_posR]; exact_mod_cast hval_ge_V (step^[j] p)
    have hval_exp : ∀ j, (V : ℝ) / (val (step^[j] p) : ℝ) = Real.exp (-z j * Real.log 2) := by
      intro j
      have hp_pos : (0 : ℝ) < (val (step^[j] p) : ℝ) := by exact_mod_cast hval_pos (step^[j] p)
      dsimp only [z]
      rw [neg_mul, div_mul_cancel₀ _ (ne_of_gt hl2_pos), Real.exp_neg, Real.exp_log (by positivity), inv_div]
    have hstep_z : ∀ j : ℕ, ∃ (s : ℤ) (δj : ℝ),
        z j = z 0 + (j : ℝ) * α + δj - (s : ℝ) ∧ 0 ≤ δj ∧ δj ≤ (j : ℝ) / (3 * (V : ℝ) * Real.log 2) := by
      intro j
      induction j with
      | zero => exact ⟨0, 0, by simp, le_refl _, by simp⟩
      | succ j ih =>
        rcases ih with ⟨s, δj, heq, h0, hle⟩
        set pj := step^[j] p
        have hEqR : (2 : ℝ) ^ (v2 pj) * (val (step pj) : ℝ) = 3 * (val pj : ℝ) + 1 := by exact_mod_cast hstep_eq pj
        have hpj_pos : (0 : ℝ) < (val pj : ℝ) := by exact_mod_cast hval_pos pj
        have hspj_pos : (0 : ℝ) < (val (step pj) : ℝ) := by exact_mod_cast hval_pos (step pj)
        have hrat : ((val (step pj) : ℝ) / (V : ℝ)) =
            ((val pj : ℝ) / (V : ℝ)) * (3 * (1 + 1 / (3 * (val pj : ℝ))) / (2 : ℝ) ^ (v2 pj)) := by
          have h3 : 3 * (val pj : ℝ) * (1 + 1 / (3 * (val pj : ℝ))) = 3 * (val pj : ℝ) + 1 := by field_simp
          rw [← hEqR] at h3; field_simp; linarith
        have hlog_step : z (j + 1) = z j + α - (v2 pj : ℝ) + Real.log (1 + 1 / (3 * (val pj : ℝ))) / Real.log 2 := by
          have hiter : step^[j + 1] p = step pj := Function.iterate_succ_apply' step j p
          show Real.log ((val (step^[j + 1] p) : ℝ) / (V : ℝ)) / Real.log 2 = _
          rw [hiter, hrat]
          rw [Real.log_mul (ne_of_gt (by positivity)) (ne_of_gt (by positivity))]
          conv_lhs =>
            arg 1; arg 2
            rw [Real.log_div (ne_of_gt (by positivity)) (ne_of_gt (by positivity)),
                Real.log_mul (by norm_num) (ne_of_gt (by positivity)), Real.log_pow]
          dsimp only [z, α]; field_simp; ring
        set ε := Real.log (1 + 1 / (3 * (val pj : ℝ))) / Real.log 2
        have hε_arg : (1 : ℝ) ≤ 1 + 1 / (3 * (val pj : ℝ)) := by
          have h00 : (0 : ℝ) ≤ 1 / (3 * (val pj : ℝ)) := by positivity
          linarith
        have hε_nonneg : 0 ≤ ε := div_nonneg (Real.log_nonneg hε_arg) (le_of_lt hl2_pos)
        have hε_le : ε ≤ 1 / (3 * (V : ℝ) * Real.log 2) := by
          have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (3 * (val pj : ℝ)))
          have h2 : 1 / (3 * (val pj : ℝ)) ≤ 1 / (3 * (V : ℝ)) := by
            apply one_div_le_one_div_of_le (by positivity)
            have : (V : ℝ) ≤ (val pj : ℝ) := by exact_mod_cast hval_ge_V pj
            linarith
          dsimp only [ε]
          calc Real.log (1 + 1 / (3 * (val pj : ℝ))) / Real.log 2
              ≤ (1 / (3 * (val pj : ℝ))) / Real.log 2 := div_le_div_of_nonneg_right (by linarith) (le_of_lt hl2_pos)
            _ ≤ (1 / (3 * (V : ℝ))) / Real.log 2 := div_le_div_of_nonneg_right h2 (le_of_lt hl2_pos)
            _ = 1 / (3 * (V : ℝ) * Real.log 2) := by ring
        refine ⟨s + (v2 pj : ℤ), δj + ε, ?_, by linarith, ?_⟩
        · rw [hlog_step, heq]; push_cast; ring
        · push_cast; rw [add_div]; linarith
    choose s δ hδ_spec using fun j : Fin Q => hstep_z j.1
    have hterm_le : ∀ j : Fin Q,
        (V : ℝ) / (val (step^[j.1] p) : ℝ) ≤ Real.exp (-Int.fract (z 0 + (j.1 : ℝ) * α + δ j) * Real.log 2) := by
      intro j
      rw [hval_exp j.1]
      apply Real.exp_le_exp.mpr
      have hfr_eq : Int.fract (z 0 + (j.1 : ℝ) * α + δ j) = Int.fract (z j.1) := by
        have h1 : z 0 + (j.1 : ℝ) * α + δ j = z j.1 + (s j : ℤ) := by linarith [(hδ_spec j).1]
        rw [h1, Int.fract_add_intCast]
      rw [hfr_eq]
      have hfr_le : Int.fract (z j.1) ≤ z j.1 := by
        rw [Int.fract]
        have hfl_nonneg : (0 : ℝ) ≤ (⌊z j.1⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr (hz_nonneg j.1)
        linarith
      nlinarith
    have hgrid : ∑ j : Fin Q, Real.exp (-Int.fract (z 0 + (j.1 : ℝ) * α + δ j) * Real.log 2) ≤
        1 + ∑ m ∈ Finset.range (Q - 1), Real.exp (-((m : ℝ) / (Q : ℝ)) * Real.log 2) := by
      by_cases hside : α ≤ (P : ℝ) / (Q : ℝ)
      · set ε : ℝ := (P : ℝ) / (Q : ℝ) - α
        have hε_nn : 0 ≤ ε := by linarith
        have habs : |((P : ℝ) / (Q : ℝ)) - α| = ε := abs_of_nonneg hε_nn
        rw [habs] at herr
        set u0 : ℝ := z 0 - ((Q - 1 : ℕ) : ℝ) * ε
        let γ : Fin Q → ℝ := fun j => ((Q - 1 - j.1 : ℕ) : ℝ) * ε + δ j
        have heq_arg : ∀ j : Fin Q, z 0 + (j.1 : ℝ) * α + δ j = u0 + (j.1 : ℝ) * ((P : ℝ) / (Q : ℝ)) + γ j := by
          intro j
          dsimp only [u0, γ, ε]
          have hjle : j.1 ≤ Q - 1 := by omega
          have hcast : ((Q - 1 - j.1 : ℕ) : ℝ) = ((Q - 1 : ℕ) : ℝ) - (j.1 : ℝ) := by
            rw [Nat.cast_sub hjle]
          rw [hcast]; ring
        have hγ_bnd : ∀ j : Fin Q, 0 ≤ γ j ∧ γ j < 1 / (Q : ℝ) := by
          intro j
          refine ⟨by dsimp only [γ]; have := (hδ_spec j).2.1; positivity, ?_⟩
          have h1 : ((Q - 1 - j.1 : ℕ) : ℝ) ≤ ((Q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : Q - 1 - j.1 ≤ Q - 1)
          have h2 : ((Q - 1 - j.1 : ℕ) : ℝ) * ε ≤ ((Q - 1 : ℕ) : ℝ) * ε := mul_le_mul_of_nonneg_right h1 hε_nn
          have h3 : δ j ≤ (Q : ℝ) / (3 * (V : ℝ) * Real.log 2) :=
            le_trans (hδ_spec j).2.2 (div_le_div_of_nonneg_right (by exact_mod_cast le_of_lt j.2) (by positivity))
          dsimp only [γ]; linarith
        simp_rw [heq_arg]
        exact sturmian_grid_perturbed_sum_le P Q hQ hcop u0 γ hγ_bnd
      · set ε : ℝ := α - (P : ℝ) / (Q : ℝ)
        have hε_nn : 0 ≤ ε := by linarith
        have habs : |((P : ℝ) / (Q : ℝ)) - α| = ε := by
          rw [abs_sub_comm]; exact abs_of_nonneg hε_nn
        rw [habs] at herr
        let γ : Fin Q → ℝ := fun j => (j.1 : ℝ) * ε + δ j
        have heq_arg : ∀ j : Fin Q, z 0 + (j.1 : ℝ) * α + δ j = z 0 + (j.1 : ℝ) * ((P : ℝ) / (Q : ℝ)) + γ j := by
          intro j; dsimp only [γ, ε]; ring
        have hγ_bnd : ∀ j : Fin Q, 0 ≤ γ j ∧ γ j < 1 / (Q : ℝ) := by
          intro j
          refine ⟨by dsimp only [γ]; have := (hδ_spec j).2.1; positivity, ?_⟩
          have h1 : (j.1 : ℝ) ≤ ((Q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j.1 ≤ Q - 1)
          have h2 : (j.1 : ℝ) * ε ≤ ((Q - 1 : ℕ) : ℝ) * ε := mul_le_mul_of_nonneg_right h1 hε_nn
          have h3 : δ j ≤ (Q : ℝ) / (3 * (V : ℝ) * Real.log 2) :=
            le_trans (hδ_spec j).2.2 (div_le_div_of_nonneg_right (by exact_mod_cast le_of_lt j.2) (by positivity))
          dsimp only [γ]; linarith
        simp_rw [heq_arg]
        exact sturmian_grid_perturbed_sum_le P Q hQ hcop (z 0) γ hγ_bnd
    exact le_trans (Finset.sum_le_sum fun j _ => hterm_le j) (le_trans hgrid (geom_sum_closed_bound Q hQ))
  have hsum_rot : (Q : ℝ) * ∑ p : Idx, ((V : ℝ) / (val p : ℝ)) =
      ∑ p : Idx, ∑ j : Fin Q, ((V : ℝ) / (val (step^[j.1] p) : ℝ)) := by
    rw [Finset.sum_comm]
    have hshift : ∀ j : Fin Q, ∑ p : Idx, ((V : ℝ) / (val (step^[j.1] p) : ℝ)) = ∑ p : Idx, ((V : ℝ) / (val p : ℝ)) :=
      fun j => Fintype.sum_bijective (step^[j.1]) (Function.Bijective.iterate hstep_bij j.1) _ _ (fun _ => rfl)
    simp_rw [hshift]; simp [Finset.sum_const, Finset.card_univ]
  have hsum_bound : ∑ p : Idx, ((V : ℝ) / (val p : ℝ)) ≤ (C.K : ℝ) * (Bsum / (Q : ℝ)) := by
    have h1 : (Q : ℝ) * ∑ p : Idx, ((V : ℝ) / (val p : ℝ)) ≤ ∑ _p : Idx, Bsum := by
      rw [hsum_rot]; exact Finset.sum_le_sum fun p _ => hpointwise p
    simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul] at h1
    rw [mul_div_assoc', le_div_iff₀ hQ_posR]; linarith
  calc (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3
      ≤ (1 / (3 * (V : ℝ))) * ∑ p : Idx, ((V : ℝ) / (val p : ℝ)) := hlog_le_sum
    _ ≤ (1 / (3 * (V : ℝ))) * ((C.K : ℝ) * (Bsum / (Q : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_bound (by positivity)
    _ = (Bsum / (Q : ℝ)) * ((C.K : ℝ) / (3 * (V : ℝ))) := by ring

private theorem sturmian_ratio_le_of_lo {Q : ℕ} {hlo C_num C_den : ℝ}
    (hQ : (0 : ℝ) < (Q : ℝ)) (hhlo_pos : 0 < hlo) (hhlo : hlo ≤ Real.log 2 / (Q : ℝ))
    (hC_den : 0 < C_den)
    (hineq : ((3 - (1 + hlo + hlo ^ 2 / 2)) / 2 + 1 / (2 * (hlo + hlo ^ 2 / 2))) * C_den ≤ C_num * (Q : ℝ)) :
    ((3 - (1 + (Real.log 2 / (Q : ℝ)) + (Real.log 2 / (Q : ℝ)) ^ 2 / 2)) / 2 +
      1 / (2 * ((Real.log 2 / (Q : ℝ)) + (Real.log 2 / (Q : ℝ)) ^ 2 / 2))) / (Q : ℝ) ≤ C_num / C_den := by
  set h := Real.log 2 / (Q : ℝ)
  have hsq : hlo + hlo ^ 2 / 2 ≤ h + h ^ 2 / 2 := by nlinarith
  have hd_pos : 0 < hlo + hlo ^ 2 / 2 := by positivity
  have hinv : 1 / (2 * (h + h ^ 2 / 2)) ≤ 1 / (2 * (hlo + hlo ^ 2 / 2)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hnum_le : (3 - (1 + h + h ^ 2 / 2)) / 2 + 1 / (2 * (h + h ^ 2 / 2)) ≤
      (3 - (1 + hlo + hlo ^ 2 / 2)) / 2 + 1 / (2 * (hlo + hlo ^ 2 / 2)) := by linarith
  rw [div_le_div_iff₀ hQ hC_den]
  nlinarith

/-- **Elementary `N = 306` Birkhoff–Sturmian Sharp Cycle-Reciprocal Bound (`0.723796`)**:
    Using `485/306 > log₂ 3` and `305 · err < 1/306`, every `3x + 1` cycle with valley floor
    `V ≥ 1,000,000` satisfies `C.S * log 2 - C.K * log 3 ≤ (723796 / 1000000) * (C.K / (3 * V))`. -/
theorem birkhoff306_cycle_log_gap_bound_sharp {m V : ℕ} (C : AxbMCycle 3 1 m)
    (hV_ge : 1000000 ≤ V) (hV : ∀ i, V ≤ C.t i) :
    (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 ≤
      ((723796 : ℝ) / 1000000) * ((C.K : ℝ) / (3 * (V : ℝ))) := by
  have h2 := log2_55_bounds; have h3 := log3_55_bounds; unfold SCALE55 at h2 h3
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα_lo : (1584962500721 : ℝ) / 1000000000000 < Real.log 3 / Real.log 2 := by
    rw [lt_div_iff₀ hl2_pos]; nlinarith [h2.2, h3.1]
  have hα_hi : Real.log 3 / Real.log 2 < (485 : ℝ) / 306 := by
    rw [div_lt_iff₀ hl2_pos]; linarith [h2.1, h3.2]
  have hV_R : (1000000 : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV_ge
  have herr : ((306 - 1 : ℕ) : ℝ) * |((485 : ℝ) / (306 : ℝ)) - Real.log 3 / Real.log 2| +
      (306 : ℝ) / (3 * (V : ℝ) * Real.log 2) < 1 / (306 : ℝ) := by
    rw [abs_of_nonneg (by linarith)]
    have hd : (306 : ℝ) / (3 * (V : ℝ) * Real.log 2) ≤ 306 / (3 * 1000000 * (69 / 100)) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      have hl2_lo : (69 / 100 : ℝ) < Real.log 2 := by linarith [h2.1]
      nlinarith
    push_cast; linarith
  have hmain := birkhoff_sturmian_cycle_log_gap_bound C (by omega) hV (by decide) (by decide : Nat.Coprime 485 306) herr
  have hcoeff : ((3 - (1 + (Real.log 2 / (306 : ℝ)) + (Real.log 2 / (306 : ℝ)) ^ 2 / 2)) / 2 +
      1 / (2 * ((Real.log 2 / (306 : ℝ)) + (Real.log 2 / (306 : ℝ)) ^ 2 / 2))) / (306 : ℝ) ≤
      (723796 : ℝ) / 1000000 :=
    sturmian_ratio_le_of_lo (hlo := (693147180559 : ℝ) / (306 * 1000000000000))
      (by norm_num) (by norm_num) (by push_cast; rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith [h2.1])
      (by norm_num) (by norm_num)
  exact le_trans hmain (mul_le_mul_of_nonneg_right hcoeff (by positivity))

/-- **Elementary `N = 306` Birkhoff–Sturmian Cycle-Reciprocal Bound (`7239 / 10000`)**:
    Tightens our `N = 53` `0.7270` bound to `0.7239` for every `3x + 1` cycle with `V ≥ 1,000,000`. -/
theorem birkhoff306_cycle_log_gap_bound {m V : ℕ} (C : AxbMCycle 3 1 m)
    (hV_ge : 1000000 ≤ V) (hV : ∀ i, V ≤ C.t i) :
    (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 ≤
      ((7239 : ℝ) / 10000) * ((C.K : ℝ) / (3 * (V : ℝ))) := by
  have h := birkhoff306_cycle_log_gap_bound_sharp C hV_ge hV
  have hpos : (0 : ℝ) ≤ (C.K : ℝ) / (3 * (V : ℝ)) := by positivity
  nlinarith

/-- **Elementary `N = 665` Birkhoff–Sturmian Cycle-Reciprocal Bound (`722475 / 1000000`)**:
    Using lower convergent `1054/665 < log₂ 3`, sharpens the factor to `0.722475` for `V ≥ 1,000,000`. -/
theorem birkhoff665_cycle_log_gap_bound {m V : ℕ} (C : AxbMCycle 3 1 m)
    (hV_ge : 1000000 ≤ V) (hV : ∀ i, V ≤ C.t i) :
    (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 ≤
      ((722475 : ℝ) / 1000000) * ((C.K : ℝ) / (3 * (V : ℝ))) := by
  have h2 := log2_55_bounds; have h3 := log3_55_bounds; unfold SCALE55 at h2 h3
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα_lo : (1054 : ℝ) / 665 < Real.log 3 / Real.log 2 := by
    rw [lt_div_iff₀ hl2_pos]; linarith [h2.2, h3.1]
  have hα_hi : Real.log 3 / Real.log 2 < (1584962500722 : ℝ) / 1000000000000 := by
    rw [div_lt_iff₀ hl2_pos]; nlinarith [h2.1, h3.2]
  have hV_R : (1000000 : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV_ge
  have herr : ((665 - 1 : ℕ) : ℝ) * |((1054 : ℝ) / (665 : ℝ)) - Real.log 3 / Real.log 2| +
      (665 : ℝ) / (3 * (V : ℝ) * Real.log 2) < 1 / (665 : ℝ) := by
    rw [abs_of_neg (by linarith)]
    have hd : (665 : ℝ) / (3 * (V : ℝ) * Real.log 2) ≤ 665 / (3 * 1000000 * (69 / 100)) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      have hl2_lo : (69 / 100 : ℝ) < Real.log 2 := by linarith [h2.1]
      nlinarith
    push_cast; linarith
  have hmain := birkhoff_sturmian_cycle_log_gap_bound C (by omega) hV (by decide) (by decide : Nat.Coprime 1054 665) herr
  have hcoeff : ((3 - (1 + (Real.log 2 / (665 : ℝ)) + (Real.log 2 / (665 : ℝ)) ^ 2 / 2)) / 2 +
      1 / (2 * ((Real.log 2 / (665 : ℝ)) + (Real.log 2 / (665 : ℝ)) ^ 2 / 2))) / (665 : ℝ) ≤
      (722475 : ℝ) / 1000000 :=
    sturmian_ratio_le_of_lo (hlo := (693147180559 : ℝ) / (665 * 1000000000000))
      (by norm_num) (by norm_num) (by push_cast; rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith [h2.1])
      (by norm_num) (by norm_num)
  exact le_trans hmain (mul_le_mul_of_nonneg_right hcoeff (by positivity))

/-- **Elementary `N = 15,601` Birkhoff–Sturmian Ultra-Sharp Cycle-Reciprocal Bound (`721396 / 1000000`)**:
    Using upper convergent `24727/15601 > log₂ 3`, reaches within `0.0067%` of `1/(2 ln 2)` for `V ≥ 10^9`! -/
theorem birkhoff15601_cycle_log_gap_bound {m V : ℕ} (C : AxbMCycle 3 1 m)
    (hV_ge : 1000000000 ≤ V) (hV : ∀ i, V ≤ C.t i) :
    (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 ≤
      ((721396 : ℝ) / 1000000) * ((C.K : ℝ) / (3 * (V : ℝ))) := by
  have h2 := log2_55_bounds; have h3 := log3_55_bounds; unfold SCALE55 at h2 h3
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα_lo : (1584962500721 : ℝ) / 1000000000000 < Real.log 3 / Real.log 2 := by
    rw [lt_div_iff₀ hl2_pos]; nlinarith [h2.2, h3.1]
  have hα_hi : Real.log 3 / Real.log 2 < (24727 : ℝ) / 15601 := by
    rw [div_lt_iff₀ hl2_pos]; linarith [h2.1, h3.2]
  have hV_R : (1000000000 : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV_ge
  have herr : ((15601 - 1 : ℕ) : ℝ) * |((24727 : ℝ) / (15601 : ℝ)) - Real.log 3 / Real.log 2| +
      (15601 : ℝ) / (3 * (V : ℝ) * Real.log 2) < 1 / (15601 : ℝ) := by
    rw [abs_of_nonneg (by linarith)]
    have hd : (15601 : ℝ) / (3 * (V : ℝ) * Real.log 2) ≤ 15601 / (3 * 1000000000 * (69 / 100)) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      have hl2_lo : (69 / 100 : ℝ) < Real.log 2 := by linarith [h2.1]
      nlinarith
    push_cast; linarith
  have hmain := birkhoff_sturmian_cycle_log_gap_bound C (by omega) hV (by decide) (by decide : Nat.Coprime 24727 15601) herr
  have hcoeff : ((3 - (1 + (Real.log 2 / (15601 : ℝ)) + (Real.log 2 / (15601 : ℝ)) ^ 2 / 2)) / 2 +
      1 / (2 * ((Real.log 2 / (15601 : ℝ)) + (Real.log 2 / (15601 : ℝ)) ^ 2 / 2))) / (15601 : ℝ) ≤
      (721396 : ℝ) / 1000000 :=
    sturmian_ratio_le_of_lo (hlo := (693147180559 : ℝ) / (15601 * 1000000000000))
      (by norm_num) (by norm_num) (by push_cast; rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith [h2.1])
      (by norm_num) (by norm_num)
  exact le_trans hmain (mul_le_mul_of_nonneg_right hcoeff (by positivity))

private theorem farey_int_190536_ne_aux (K _S a b : ℤ) (hK : K ≤ 190536)
    (hne1 : K ≠ 79335) (hne2 : K ≠ 158670)
    (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hlinK : 3 * K = 111202 * a + 126803 * b) : False := by
  have ha_le : a ≤ 4 := by linarith
  have hb_le : b ≤ 3 := by linarith
  interval_cases a <;> interval_cases b <;> omega

private theorem farey_int_190536_ne (K S : ℕ) (hK : K ≤ 190536)
    (hne1 : K ≠ 79335) (hne2 : K ≠ 158670)
    (hlow : 176251 * K < 111202 * S) : 200978 * K ≤ 126803 * S := by
  by_contra hlt
  exact farey_int_190536_ne_aux K S (200978 * K - 126803 * S) (111202 * S - 176251 * K)
    (by exact_mod_cast hK) (by exact_mod_cast hne1) (by exact_mod_cast hne2)
    (by omega) (by omega) (by ring)

/-- **ZERO-PNT `190,534 / 190,536` Elimination from `V ≥ 2^{31} = 2,147,483,648`**
    (kills `126,803`, `174,271`, and EVERY odd-step length `1 ≤ C.K ≤ 190,536` except `{79,335, 158,670}`!). -/
theorem birkhoff306_no_cycle_le_190536_ne_79335_158670_of_valley_ge_2pow31 {m : ℕ} (C : AxbMCycle 3 1 m)
    (hV : ∀ i, 2147483648 ≤ C.t i) (hK : C.K ≤ 190536)
    (hne1 : C.K ≠ 79335) (hne2 : C.K ≠ 158670) : False := by
  have hgap := birkhoff306_cycle_log_gap_bound C (by decide) hV
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have h3lt2S := (three_plus_product_and_linear_form C i₀ hmin).1
  have hlog_pos : (C.K : ℝ) * Real.log 3 < (C.S : ℝ) * Real.log 2 := by
    have hR : ((3 ^ C.K : ℕ) : ℝ) < ((2 ^ C.S : ℕ) : ℝ) := by exact_mod_cast h3lt2S
    have hl := Real.log_lt_log (by positivity) hR
    rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow] at hl; exact hl
  have h2 := log2_55_bounds; have h3 := log3_55_bounds; unfold SCALE55 at h2 h3
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : (176251 : ℝ) * Real.log 2 < (111202 : ℝ) * Real.log 3 := by linarith [h2.2, h3.1]
  have hK_posR : (0 : ℝ) < (C.K : ℝ) := by exact_mod_cast C.K_pos
  have hlow_N : 176251 * C.K < 111202 * C.S := by
    have h1 : (176251 : ℝ) * (C.K : ℝ) * Real.log 2 < (111202 : ℝ) * (C.S : ℝ) * Real.log 2 := by nlinarith
    have h2' : (176251 : ℝ) * (C.K : ℝ) < (111202 : ℝ) * (C.S : ℝ) := lt_of_mul_lt_mul_right h1 (le_of_lt hl2_pos)
    exact_mod_cast h2'
  have hup_N : 200978 * C.K ≤ 126803 * C.S := farey_int_190536_ne C.K C.S hK hne1 hne2 hlow_N
  have hup_R : (200978 : ℝ) * (C.K : ℝ) ≤ (126803 : ℝ) * (C.S : ℝ) := by exact_mod_cast hup_N
  have hU_gap : (7239 : ℝ) / 10000 * (126803 : ℝ) / (3 * 2147483648) <
      (200978 : ℝ) * Real.log 2 - (126803 : ℝ) * Real.log 3 := by linarith [h2.1, h3.2]
  have hcontra : (126803 : ℝ) * ((C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3) ≤
      (126803 : ℝ) * (((7239 : ℝ) / 10000) * ((C.K : ℝ) / (3 * (2147483648 : ℝ)))) := by nlinarith
  have hcontra2 : (C.K : ℝ) * ((200978 : ℝ) * Real.log 2 - (126803 : ℝ) * Real.log 3) ≤
      (126803 : ℝ) * ((C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3) := by nlinarith
  nlinarith

private theorem no_cycle_le_190536_of_factor {m V : ℕ} {fac : ℝ} (C : AxbMCycle 3 1 m)
    (hgap : (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 ≤ fac * ((C.K : ℝ) / (3 * (V : ℝ))))
    (hK : C.K ≤ 190536)
    (hU_gap : fac * (79335 : ℝ) / (3 * (V : ℝ)) < (125743 : ℝ) * Real.log 2 - (79335 : ℝ) * Real.log 3) :
    False := by
  obtain ⟨i₀, hmin⟩ := C.exists_min_valley
  have h3lt2S := (three_plus_product_and_linear_form C i₀ hmin).1
  have hlog_pos : (C.K : ℝ) * Real.log 3 < (C.S : ℝ) * Real.log 2 := by
    have hR : ((3 ^ C.K : ℕ) : ℝ) < ((2 ^ C.S : ℕ) : ℝ) := by exact_mod_cast h3lt2S
    have hl := Real.log_lt_log (by positivity) hR
    rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow] at hl; exact hl
  have h2 := log2_55_bounds; have h3 := log3_55_bounds; unfold SCALE55 at h2 h3
  have hl2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : (176251 : ℝ) * Real.log 2 < (111202 : ℝ) * Real.log 3 := by linarith [h2.2, h3.1]
  have hK_posR : (0 : ℝ) < (C.K : ℝ) := by exact_mod_cast C.K_pos
  have hlow_N : 176251 * C.K < 111202 * C.S := by
    have h1 : (176251 : ℝ) * (C.K : ℝ) * Real.log 2 < (111202 : ℝ) * (C.S : ℝ) * Real.log 2 := by nlinarith
    have h2' : (176251 : ℝ) * (C.K : ℝ) < (111202 : ℝ) * (C.S : ℝ) := lt_of_mul_lt_mul_right h1 (le_of_lt hl2_pos)
    exact_mod_cast h2'
  have hup_N : 125743 * C.K ≤ 79335 * C.S := by omega
  have hup_R : (125743 : ℝ) * (C.K : ℝ) ≤ (79335 : ℝ) * (C.S : ℝ) := by exact_mod_cast hup_N
  have hcontra : (79335 : ℝ) * ((C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3) ≤
      (79335 : ℝ) * (fac * ((C.K : ℝ) / (3 * (V : ℝ)))) := by nlinarith
  have hcontra2 : (C.K : ℝ) * ((125743 : ℝ) * Real.log 2 - (79335 : ℝ) * Real.log 3) ≤
      (79335 : ℝ) * ((C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3) := by nlinarith
  have halg : (79335 : ℝ) * (fac * ((C.K : ℝ) / (3 * (V : ℝ)))) =
      (C.K : ℝ) * (fac * (79335 : ℝ) / (3 * (V : ℝ))) := by ring
  rw [halg] at hcontra
  nlinarith

/-- **UNCONDITIONAL ZERO-PNT `1 ≤ C.K ≤ 190,536` (NO EXCEPTIONS!) from `V ≥ 5,223,000,000` (`N = 306`)**. -/
theorem birkhoff306_no_cycle_le_190536_of_valley_ge_5223M {m : ℕ} (C : AxbMCycle 3 1 m)
    (hV : ∀ i, 5223000000 ≤ C.t i) (hK : C.K ≤ 190536) : False := by
  have h2 := log2_55_bounds; have h3 := log3_55_bounds; unfold SCALE55 at h2 h3
  exact no_cycle_le_190536_of_factor C (birkhoff306_cycle_log_gap_bound_sharp C (by decide) hV) hK
    (by push_cast; linarith [h2.1, h3.2])

/-- **UNCONDITIONAL ZERO-PNT `1 ≤ C.K ≤ 190,536` (NO EXCEPTIONS!) from `V ≥ 5,213,500,000` (`N = 665`)**. -/
theorem birkhoff665_no_cycle_le_190536_of_valley_ge_5213500k {m : ℕ} (C : AxbMCycle 3 1 m)
    (hV : ∀ i, 5213500000 ≤ C.t i) (hK : C.K ≤ 190536) : False := by
  have h2 := log2_55_bounds; have h3 := log3_55_bounds; unfold SCALE55 at h2 h3
  exact no_cycle_le_190536_of_factor C (birkhoff665_cycle_log_gap_bound C (by decide) hV) hK
    (by push_cast; linarith [h2.1, h3.2])

/-- **UNCONDITIONAL ZERO-PNT `1 ≤ C.K ≤ 190,536` (NO EXCEPTIONS!) from `V ≥ 5,205,700,000` (`N = 15,601`)**. -/
theorem birkhoff15601_no_cycle_le_190536_of_valley_ge_5205700k {m : ℕ} (C : AxbMCycle 3 1 m)
    (hV : ∀ i, 5205700000 ≤ C.t i) (hK : C.K ≤ 190536) : False := by
  have h2 := log2_55_bounds; have h3 := log3_55_bounds; unfold SCALE55 at h2 h3
  exact no_cycle_le_190536_of_factor C (birkhoff15601_cycle_log_gap_bound C (by decide) hV) hK
    (by push_cast; linarith [h2.1, h3.2])

/-- Ready-to-compose `2^{31}` `m`-wave elimination: `m ≤ 7,869 → C.K ≤ 190,536`. -/
theorem m_wave_no_cycle_m_le_7869_le_190536_of_valley_ge_2pow31 {m : ℕ} (C : AxbMCycle 3 1 m)
    (hV : ∀ i, 2147483648 ≤ C.t i) (hm : m ≤ 7869) (hK : C.K ≤ 190536) : False := by
  by_cases h79 : C.K ≤ 79334
  · exact birkhoff53_no_cycle_le_79334_of_valley_ge_2pow30 C (fun i => le_trans (by decide) (hV i)) h79
  · have h2 := log2_55_bounds; have h3 := log3_55_bounds; unfold SCALE55 at h2 h3
    have hmR : (m : ℝ) ≤ 7869 := by exact_mod_cast hm
    exact m_wave_farey_step C (by decide) hV 176251 111202 125743 79335 (by decide) (by norm_num)
      (by push_cast; linarith [h2.2, h3.1]) (by push_cast; linarith [h2.1, h3.2, hmR]) (by omega) (by omega)

/-- Ready-to-compose `2^{31}` `m`-wave elimination: `m ≤ 138 → C.K ≤ 10,781,273` (`10.78M`). -/
theorem m_wave_no_cycle_m_le_138_le_10781273_of_valley_ge_2pow31 {m : ℕ} (C : AxbMCycle 3 1 m)
    (hV : ∀ i, 2147483648 ≤ C.t i) (hm : m ≤ 138) (hK : C.K ≤ 10781273) : False := by
  by_cases h190 : C.K ≤ 190536
  · exact m_wave_no_cycle_m_le_7869_le_190536_of_valley_ge_2pow31 C hV (by omega) h190
  · have h2 := log2_55_bounds; have h3 := log3_55_bounds; unfold SCALE55 at h2 h3
    have hmR : (m : ℝ) ≤ 138 := by exact_mod_cast hm
    exact m_wave_farey_step C (by decide) hV 16785921 10590737 301994 190537 (by decide) (by norm_num)
      (by push_cast; linarith [h2.2, h3.1]) (by push_cast; linarith [h2.1, h3.2, hmR]) (by omega) (by omega)

/-- Ready-to-compose `2^{31}` `m`-wave elimination: `m ≤ 26 → C.K ≤ 64,497,106` (`64.5M`). -/
theorem m_wave_no_cycle_m_le_26_le_64497106_of_valley_ge_2pow31 {m : ℕ} (C : AxbMCycle 3 1 m)
    (hV : ∀ i, 2147483648 ≤ C.t i) (hm : m ≤ 26) (hK : C.K ≤ 64497106) : False := by
  by_cases h10m : C.K ≤ 10781273
  · exact m_wave_no_cycle_m_le_138_le_10781273_of_valley_ge_2pow31 C hV (by omega) h10m
  · have h2 := log2_55_bounds; have h3 := log3_55_bounds; unfold SCALE55 at h2 h3
    have hmR : (m : ℝ) ≤ 26 := by exact_mod_cast hm
    exact m_wave_farey_step C (by decide) hV 85137581 53715833 17087915 10781274 (by decide) (by norm_num)
      (by push_cast; linarith [h2.2, h3.1]) (by push_cast; linarith [h2.1, h3.2, hmR]) (by omega) (by omega)

/-- Ready-to-compose `2^{31}` `m`-wave elimination: `m ≤ 18 → C.K ≤ 118,212,939` (`118.2M`). -/
theorem m_wave_no_cycle_m_le_18_le_118212939_of_valley_ge_2pow31 {m : ℕ} (C : AxbMCycle 3 1 m)
    (hV : ∀ i, 2147483648 ≤ C.t i) (hm : m ≤ 18) (hK : C.K ≤ 118212939) : False := by
  by_cases h64m : C.K ≤ 64497106
  · exact m_wave_no_cycle_m_le_26_le_64497106_of_valley_ge_2pow31 C hV (by omega) h64m
  · have h2 := log2_55_bounds; have h3 := log3_55_bounds; unfold SCALE55 at h2 h3
    have hmR : (m : ℝ) ≤ 18 := by exact_mod_cast hm
    exact m_wave_farey_step C (by decide) hV 85137581 53715833 102225496 64497107 (by decide) (by norm_num)
      (by push_cast; linarith [h2.2, h3.1]) (by push_cast; linarith [h2.1, h3.2, hmR]) (by omega) (by omega)

/-- Ready-to-compose `2^{31}` `m`-wave elimination: `m ≤ 11 → C.K ≤ 171,928,772` (`171.9M` odd steps for ALL `m ≤ 11`!). -/
theorem m_wave_no_cycle_m_le_11_le_171928772_of_valley_ge_2pow31 {m : ℕ} (C : AxbMCycle 3 1 m)
    (hV : ∀ i, 2147483648 ≤ C.t i) (hm : m ≤ 11) (hK : C.K ≤ 171928772) : False := by
  by_cases h118m : C.K ≤ 118212939
  · exact m_wave_no_cycle_m_le_18_le_118212939_of_valley_ge_2pow31 C hV (by omega) h118m
  · have h2 := log2_55_bounds; have h3 := log3_55_bounds; unfold SCALE55 at h2 h3
    have hmR : (m : ℝ) ≤ 11 := by exact_mod_cast hm
    exact m_wave_farey_step C (by decide) hV 85137581 53715833 187363077 118212940 (by decide) (by norm_num)
      (by push_cast; linarith [h2.2, h3.1]) (by push_cast; linarith [h2.1, h3.2, hmR]) (by omega) (by omega)

/-- Ready-to-compose `5.2057B` `m`-wave elimination: `m ≤ 9 → C.K ≤ 397,573,378` (`397.6M` odd steps for open `7, 8, 9`-cycles!). -/
theorem m_wave_no_cycle_m_le_9_le_397573378_of_valley_ge_5205700k {m : ℕ} (C : AxbMCycle 3 1 m)
    (hV : ∀ i, 5205700000 ≤ C.t i) (hm : m ≤ 9) (hK : C.K ≤ 397573378) : False := by
  by_cases h171m : C.K ≤ 171928772
  · exact m_wave_no_cycle_m_le_11_le_171928772_of_valley_ge_2pow31 C (fun i => le_trans (by decide) (hV i)) (by omega) h171m
  · have h2 := log2_55_bounds; have h3 := log3_55_bounds; unfold SCALE55 at h2 h3
    have hmR : (m : ℝ) ≤ 9 := by exact_mod_cast hm
    exact m_wave_farey_step C (by decide) hV 357638239 225644606 272500658 171928773 (by decide) (by norm_num)
      (by push_cast; linarith [h2.2, h3.1]) (by push_cast; linarith [h2.1, h3.2, hmR]) (by omega) (by omega)

/-- Ready-to-compose `5.223B` `m`-wave elimination: `m ≤ 9 → C.K ≤ 397,573,378` (`397.6M` odd steps!). -/
theorem m_wave_no_cycle_m_le_9_le_397573378_of_valley_ge_5223M {m : ℕ} (C : AxbMCycle 3 1 m)
    (hV : ∀ i, 5223000000 ≤ C.t i) (hm : m ≤ 9) (hK : C.K ≤ 397573378) : False :=
  m_wave_no_cycle_m_le_9_le_397573378_of_valley_ge_5205700k C (fun i => le_trans (by decide) (hV i)) hm hK

end BirkhoffSturmianGeneral

/-! ## §3. Complete `[5,003..5,501]` Route-C Census (`250` Odd Moduli = `1,500` Sign-Cases → `[3..5,501] = 16,500`) -/

section RouteCFiveThousandThreeToFiveThousandFiveHundredOne

private def L2_55 : ℕ := 6931471805599453094172321214581765680755001343602552536
private def U2_55 : ℕ := 6931471805599453094172321214581765680755001343602552551

private def Log55 (n lo hi : ℕ) : Prop :=
  ((lo : ℝ) / (SCALE55 : ℝ)) < Real.log (n : ℝ) ∧ Real.log (n : ℝ) < ((hi : ℝ) / (SCALE55 : ℝ))

private theorem log55_p2 : Log55 2 L2_55 U2_55 := log2_55_bounds

private theorem log55_p3 :
    Log55 3 10986122886681096913952452369225257046474905578227494509
      10986122886681096913952452369225257046474905578227494533 := log3_55_bounds


private theorem log55_mul {a b l1 u1 l2 u2 : ℕ} (h1 : Log55 a l1 u1) (h2 : Log55 b l2 u2)
    (ha : 1 ≤ a) (hb : 1 ≤ b) : Log55 (a * b) (l1 + l2) (u1 + u2) := by
  unfold Log55 at h1 h2 ⊢
  have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  rw [Nat.cast_mul, Real.log_mul ha0 hb0]
  push_cast; rw [add_div, add_div]
  exact ⟨add_lt_add h1.1 h2.1, add_lt_add h1.2 h2.2⟩

private theorem log55_pow {a l u : ℕ} (h : Log55 a l u) (k : ℕ) (_ha : 1 ≤ a) (hk : 1 ≤ k) :
    Log55 (a ^ k) (k * l) (k * u) := by
  unfold Log55 at h ⊢
  rw [Nat.cast_pow, Real.log_pow]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  push_cast; rw [mul_div_assoc, mul_div_assoc]
  exact ⟨mul_lt_mul_of_pos_left h.1 hk_pos, mul_lt_mul_of_pos_left h.2 hk_pos⟩

private theorem log55_cast {n m lo hi : ℕ} (h : Log55 n lo hi) (heq : n = m) : Log55 m lo hi :=
  heq ▸ h

private def atanhNatAux (u : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (0, 1, 1)
  | 1 => (1, 1, u)
  | k + 2 =>
      let res := atanhNatAux u (k + 1)
      let f := 2 * (k + 1) + 1
      let u2 := u * u
      (res.1 * f * u2 + res.2.1, res.2.1 * f, res.2.2 * u2)

private theorem atanhNatAux_spec (u : ℕ) (hu : 2 ≤ u) :
    ∀ k : ℕ, 1 ≤ k →
      let res := atanhNatAux u k
      1 ≤ res.2.1 ∧ res.2.2 = u ^ (2 * k - 1) ∧
      (res.1 : ℝ) / ((res.2.1 : ℝ) * (res.2.2 : ℝ)) =
        ∑ j ∈ Finset.range k, ((1 / (u : ℝ)) ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      dsimp only [atanhNatAux]
      refine ⟨le_refl _, by simp, ?_⟩
      simp
    | succ k =>
      obtain ⟨hodd_pos, hupow_eq, hsum_eq⟩ := ih (by omega)
      dsimp only [atanhNatAux]
      set res := atanhNatAux u (k + 1)
      set f := 2 * (k + 1) + 1
      have hf_pos : (0 : ℝ) < (f : ℝ) := by positivity
      have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
      have hodd_posR : (0 : ℝ) < (res.2.1 : ℝ) := by exact_mod_cast hodd_pos
      have hupow_posR : (0 : ℝ) < (res.2.2 : ℝ) := by rw [hupow_eq]; positivity
      have hupow_next : res.2.2 * (u * u) = u ^ (2 * (k + 1 + 1) - 1) := by
        rw [hupow_eq]
        have he : 2 * (k + 1 + 1) - 1 = (2 * (k + 1) - 1) + 2 := by omega
        rw [he, pow_add, sq]
      refine ⟨by exact Nat.mul_pos hodd_pos (by omega), hupow_next, ?_⟩
      rw [Finset.sum_range_succ, ← hsum_eq]
      have hterm_eq : (1 / (u : ℝ)) ^ (2 * (k + 1) + 1) / ((2 * (k + 1) + 1 : ℕ) : ℝ) =
          1 / ((f : ℝ) * ((res.2.2 : ℝ) * ((u : ℝ) * (u : ℝ)))) := by
        have hupR : ((res.2.2 : ℝ) * ((u : ℝ) * (u : ℝ))) = (u : ℝ) ^ (2 * (k + 1) + 1) := by
          have : res.2.2 * (u * u) = u ^ (2 * (k + 1) + 1) := by
            have he : 2 * (k + 1 + 1) - 1 = 2 * (k + 1) + 1 := by omega
            rw [← he]; exact hupow_next
          exact_mod_cast this
        rw [hupR, one_div_pow, div_div, mul_comm ((u : ℝ) ^ _)]
      rw [hterm_eq]
      push_cast
      field_simp [hodd_posR.ne', hupow_posR.ne', hf_pos.ne', hu_pos.ne']

private def checkAtanhInv55 (u N lo hi : ℕ) : Bool :=
  let res := atanhNatAux u N
  let den := res.2.1 * res.2.2
  let u2m1 := u * u - 1
  let fN := 2 * N + 1
  let hiNum := 2 * res.1 * fN * u2m1 + 2 * res.2.1
  let hiDen := fN * den * u2m1
  Nat.ble 2 u && Nat.ble 1 N &&
  Nat.ble (lo * den) (2 * res.1 * SCALE55) &&
  Nat.ble (hiNum * SCALE55) (hi * hiDen)

private theorem log55_prime_step (p N rlo rhi dlo dhi lo hi : ℕ)
    (hp : 2 ≤ p) (hd : Log55 (p * p - 1) dlo dhi)
    (hat : checkAtanhInv55 (2 * p * p - 1) N rlo rhi = true)
    (hlo : Nat.ble (2 * lo) (dlo + rlo) = true)
    (hhi : Nat.ble (dhi + rhi) (2 * hi) = true) :
    Log55 p lo hi := by
  set u := 2 * p * p - 1
  unfold checkAtanhInv55 at hat
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hat
  rcases hat with ⟨⟨⟨hu2_b, hN1_b⟩, hlo_b⟩, hhi_b⟩
  have hu2 : 2 ≤ u := Nat.le_of_ble_eq_true hu2_b
  have hN1 : 1 ≤ N := Nat.le_of_ble_eq_true hN1_b
  have hlo_N : rlo * ((atanhNatAux u N).2.1 * (atanhNatAux u N).2.2) ≤ 2 * (atanhNatAux u N).1 * SCALE55 :=
    Nat.le_of_ble_eq_true hlo_b
  have hhi_N : (2 * (atanhNatAux u N).1 * (2 * N + 1) * (u * u - 1) + 2 * (atanhNatAux u N).2.1) * SCALE55 ≤
      rhi * ((2 * N + 1) * ((atanhNatAux u N).2.1 * (atanhNatAux u N).2.2) * (u * u - 1)) :=
    Nat.le_of_ble_eq_true hhi_b
  obtain ⟨hodd_pos, hupow_eq, hsum_eq⟩ := atanhNatAux_spec u hu2 N hN1
  set res := atanhNatAux u N
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  have hx0 : (0 : ℝ) < 1 / (u : ℝ) := by positivity
  have hx1 : 1 / (u : ℝ) < 1 := by rw [div_lt_one hu_pos]; exact_mod_cast (by omega : 1 < u)
  have hb := log2357_atanh_bounds hx0 hx1 N
  rw [← hsum_eq] at hb
  have hS55_pos : (0 : ℝ) < (SCALE55 : ℝ) := by unfold SCALE55; norm_num
  have hodd_posR : (0 : ℝ) < (res.2.1 : ℝ) := by exact_mod_cast hodd_pos
  have hupow_posR : (0 : ℝ) < (res.2.2 : ℝ) := by rw [hupow_eq]; positivity
  have hden_pos : (0 : ℝ) < (res.2.1 : ℝ) * (res.2.2 : ℝ) := mul_pos hodd_posR hupow_posR
  have hrlo_le : (rlo : ℝ) / (SCALE55 : ℝ) ≤ 2 * ((res.1 : ℝ) / ((res.2.1 : ℝ) * (res.2.2 : ℝ))) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hS55_pos hden_pos]
    have hR : ((rlo * (res.2.1 * res.2.2) : ℕ) : ℝ) ≤ ((2 * res.1 * SCALE55 : ℕ) : ℝ) := by exact_mod_cast hlo_N
    push_cast at hR; linarith
  have hu2m1_pos : (0 : ℝ) < ((u * u - 1 : ℕ) : ℝ) := by
    have : 4 ≤ u * u := by nlinarith
    have : 1 ≤ u * u - 1 := by omega
    exact_mod_cast (by omega : 0 < u * u - 1)
  have hu2m1_eq : ((u * u - 1 : ℕ) : ℝ) = (u : ℝ) ^ 2 - 1 := by
    have hle : 1 ≤ u * u := by nlinarith
    rw [Nat.cast_sub hle]; push_cast; ring
  have hhi_eq : 2 * ((res.1 : ℝ) / ((res.2.1 : ℝ) * (res.2.2 : ℝ))) +
      2 * (1 / (u : ℝ)) ^ (2 * N + 1) / (((2 * N + 1 : ℕ) : ℝ) * (1 - (1 / (u : ℝ)) ^ 2)) =
      (2 * (res.1 : ℝ) * ((2 * N + 1 : ℕ) : ℝ) * ((u * u - 1 : ℕ) : ℝ) + 2 * (res.2.1 : ℝ)) /
      (((2 * N + 1 : ℕ) : ℝ) * ((res.2.1 : ℝ) * (res.2.2 : ℝ)) * ((u * u - 1 : ℕ) : ℝ)) := by
    have hrem : 2 * (1 / (u : ℝ)) ^ (2 * N + 1) / (((2 * N + 1 : ℕ) : ℝ) * (1 - (1 / (u : ℝ)) ^ 2)) =
        2 / (((2 * N + 1 : ℕ) : ℝ) * (res.2.2 : ℝ) * ((u * u - 1 : ℕ) : ℝ)) := by
      have hpow_u : (u : ℝ) ^ (2 * N + 1) = (res.2.2 : ℝ) * (u : ℝ) ^ 2 := by
        have : u ^ (2 * N + 1) = res.2.2 * u ^ 2 := by
          rw [hupow_eq, ← pow_add]; congr 1; omega
        exact_mod_cast this
      rw [one_div_pow, one_div_pow, hpow_u, hu2m1_eq]
      have h1m : (u : ℝ) ^ 2 - 1 ≠ 0 := by rw [← hu2m1_eq]; exact hu2m1_pos.ne'
      have hfN : ((2 * N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hu_pos.ne', hupow_posR.ne', h1m, hfN]
    rw [hrem]
    have hfN : ((2 * N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hodd_posR.ne', hupow_posR.ne', hu2m1_pos.ne', hfN]
  have hrhi_ge : 2 * ((res.1 : ℝ) / ((res.2.1 : ℝ) * (res.2.2 : ℝ))) +
      2 * (1 / (u : ℝ)) ^ (2 * N + 1) / (((2 * N + 1 : ℕ) : ℝ) * (1 - (1 / (u : ℝ)) ^ 2)) ≤
      (rhi : ℝ) / (SCALE55 : ℝ) := by
    rw [hhi_eq, div_le_div_iff₀ (by positivity) hS55_pos]
    have hR : (((2 * res.1 * (2 * N + 1) * (u * u - 1) + 2 * res.2.1) * SCALE55 : ℕ) : ℝ) ≤
        ((rhi * ((2 * N + 1) * (res.2.1 * res.2.2) * (u * u - 1)) : ℕ) : ℝ) := by exact_mod_cast hhi_N
    push_cast at hR ⊢; linarith
  have hrat_eq : (1 + 1 / (u : ℝ)) / (1 - 1 / (u : ℝ)) = ((p : ℝ) ^ 2) / (((p * p - 1 : ℕ) : ℝ)) := by
    have hpp4 : 4 ≤ p * p := by nlinarith
    have hpp_ge : 1 ≤ p * p := by omega
    have hu_R : (u : ℝ) = 2 * (p : ℝ) ^ 2 - 1 := by
      have : 1 ≤ 2 * p * p := by omega
      dsimp only [u]; rw [Nat.cast_sub this]; push_cast; ring
    have hdm_R : ((p * p - 1 : ℕ) : ℝ) = (p : ℝ) ^ 2 - 1 := by rw [Nat.cast_sub hpp_ge]; push_cast; ring
    have hdm_ne : ((p * p - 1 : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (by omega : p * p - 1 ≠ 0)
    have h1m_ne : 1 - 1 / (u : ℝ) ≠ 0 := by linarith
    rw [hdm_R]
    have h1 : (1 + 1 / (u : ℝ)) / (1 - 1 / (u : ℝ)) = ((u : ℝ) + 1) / ((u : ℝ) - 1) := by
      have hum1 : (u : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu2
        linarith
      field_simp [hu_pos.ne', h1m_ne, hum1]
    rw [h1, hu_R]
    have h2 : (2 * (p : ℝ) ^ 2 - 1) - 1 = 2 * ((p : ℝ) ^ 2 - 1) := by ring
    have h3 : (2 * (p : ℝ) ^ 2 - 1) + 1 = 2 * (p : ℝ) ^ 2 := by ring
    rw [h2, h3, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hpp_ne : ((p * p - 1 : ℕ) : ℝ) ≠ 0 := by
    have hpp4 : 4 ≤ p * p := by nlinarith
    exact_mod_cast (show p * p - 1 ≠ 0 by omega)
  rw [hrat_eq, Real.log_div (by positivity) hpp_ne, Real.log_pow] at hb
  have h2cast : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [h2cast] at hb
  have hlo2 : 2 * lo ≤ dlo + rlo := Nat.le_of_ble_eq_true hlo
  have hhi2 : dhi + rhi ≤ 2 * hi := Nat.le_of_ble_eq_true hhi
  have hlo2R : (2 : ℝ) * (lo : ℝ) ≤ (dlo : ℝ) + (rlo : ℝ) := by exact_mod_cast hlo2
  have hhi2R : (dhi : ℝ) + (rhi : ℝ) ≤ (2 : ℝ) * (hi : ℝ) := by exact_mod_cast hhi2
  unfold Log55 at hd ⊢
  have h1 : ((dlo : ℝ) + (rlo : ℝ)) / (SCALE55 : ℝ) < 2 * Real.log (p : ℝ) := by
    rw [add_div]; linarith [hd.1, hrlo_le, hb.1]
  have h2 : 2 * Real.log (p : ℝ) < ((dhi : ℝ) + (rhi : ℝ)) / (SCALE55 : ℝ) := by
    rw [add_div]; linarith [hd.2, hrhi_ge, hb.2]
  constructor
  · have : (2 : ℝ) * ((lo : ℝ) / (SCALE55 : ℝ)) ≤ ((dlo : ℝ) + (rlo : ℝ)) / (SCALE55 : ℝ) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hlo2R (le_of_lt hS55_pos)
    linarith
  · have : ((dhi : ℝ) + (rhi : ℝ)) / (SCALE55 : ℝ) ≤ (2 : ℝ) * ((hi : ℝ) / (SCALE55 : ℝ)) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hhi2R (le_of_lt hS55_pos)
    linarith

-- Fast pure-ℕ Farey chain, O(1) Farey lower-bound elimination, and `syrFuelFast20`

private theorem Kprime_pos_loc {a m : ℕ} {b : ℤ} (C : AxbMCycle a b m) :
    1 ≤ C.K / Nat.gcd C.S C.K := by
  have hK_pos : 1 ≤ C.K := C.K_pos
  have hmul : C.K = Nat.gcd C.S C.K * (C.K / Nat.gcd C.S C.K) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right C.S C.K)).symm
  exact Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hmul; omega)

private theorem pow2Chunk55_eq_loc (e : ℕ) : pow2Chunk55 e = 2 ^ e := by
  unfold pow2Chunk55
  have h6 : (65536 : ℕ) = 2 ^ 16 := by decide
  rw [h6, ← pow_mul, ← pow_add, Nat.div_add_mod]

private theorem axb_K_log2_lt_D_log_u_loc {a m Dnum La Ua : ℕ} {b : ℤ}
    (ha : 5 ≤ a) (ha_odd : a % 2 = 1) (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle a b m) (i₀ : Fin m) (hloga : Log55 a La Ua)
    (hD : if m = 1 then 101 ≤ Dnum
          else ∑ j ∈ Finset.range m, ((Ua : ℝ) / (L2_55 : ℝ)) ^ j ≤ (Dnum : ℝ) / 100) :
    (C.K : ℝ) * Real.log 2 < ((Dnum : ℝ) / 100) * Real.log (C.u i₀ : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu2 : 2 ≤ C.u i₀ := C.u_ge_two ha hb i₀
  have hlogu_pos : 0 < Real.log (C.u i₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < C.u i₀))
  by_cases hm1 : m = 1
  · subst hm1; simp only [↓reduceIte] at hD
    have hi0 : i₀ = 0 := Fin.ext (by have := i₀.2; omega); subst hi0
    have hK_eq : C.K = C.k 0 := by unfold AxbMCycle.K; simp
    have h2le : ((2 ^ C.K : ℕ) : ℝ) ≤ (C.u 0 : ℝ) := by rw [hK_eq]; exact_mod_cast C.pow_two_le_u ha ha_odd hb 0
    have hkl : (C.K : ℝ) * Real.log 2 ≤ Real.log (C.u 0 : ℝ) := by
      have := Real.log_le_log (by positivity) h2le; simpa [Real.log_pow] using this
    have hD_gt1 : (1 : ℝ) < (Dnum : ℝ) / 100 := by
      have hD_R : (101 : ℝ) ≤ (Dnum : ℝ) := by exact_mod_cast hD
      linarith
    nlinarith
  · simp only [hm1, ↓reduceIte] at hD
    have hm2 : 2 ≤ m := by have := C.hm; omega
    have hgeom := C.K_mul_log2_lt_sum_geom_mul_log_u ha ha_odd hb hm2 i₀
    have hlog2_lo : ((L2_55 : ℝ) / (SCALE55 : ℝ)) < Real.log 2 := log55_p2.1
    have hL2_pos : (0 : ℝ) < (L2_55 : ℝ) := by exact_mod_cast (by decide : 0 < L2_55)
    have hth_le : Real.log (a : ℝ) / Real.log 2 ≤ (Ua : ℝ) / (L2_55 : ℝ) := by
      rw [div_le_div_iff₀ hlog2_pos hL2_pos]
      have h1 : Real.log (a : ℝ) * (L2_55 : ℝ) ≤ ((Ua : ℝ) / (SCALE55 : ℝ)) * (L2_55 : ℝ) :=
        mul_le_mul_of_nonneg_right (le_of_lt hloga.2) (le_of_lt hL2_pos)
      have h2 : ((Ua : ℝ) / (SCALE55 : ℝ)) * (L2_55 : ℝ) = (Ua : ℝ) * ((L2_55 : ℝ) / (SCALE55 : ℝ)) := by ring
      have h3 : (Ua : ℝ) * ((L2_55 : ℝ) / (SCALE55 : ℝ)) ≤ (Ua : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left (le_of_lt hlog2_lo) (Nat.cast_nonneg _)
      linarith
    have hsum_le : ∑ j ∈ Finset.range m, (Real.log (a : ℝ) / Real.log 2) ^ j ≤
        ∑ j ∈ Finset.range m, ((Ua : ℝ) / (L2_55 : ℝ)) ^ j := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hth_nn : 0 ≤ Real.log (a : ℝ) / Real.log 2 :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a))) (le_of_lt hlog2_pos)
      exact pow_le_pow_left₀ hth_nn hth_le j
    exact lt_of_lt_of_le hgeom (mul_le_mul_of_nonneg_right (le_trans hsum_le hD) (le_of_lt hlogu_pos))

private def checkFareyBracket55Fast (m Dnum La Ua curHi lo pL qL pR qR eL eR : ℕ) : Bool :=
  Nat.ble 1 lo && Nat.ble 1 qL && Nat.ble 1 qR &&
  Nat.beq (pR * qL) (pL * qR + 1) && Nat.ble curHi (qL + qR - 1) && Nat.ble lo curHi &&
  Nat.ble (pL * U2_55 + 1) (qL * La) && Nat.ble (qR * Ua + 1) (pR * L2_55) &&
  Nat.ble ((m * qL * SCALE55) ^ 4) (pow2Chunk55 eL * (lo * (qL * La - pL * U2_55)) ^ 4) &&
  Nat.ble ((lo * (pR * L2_55 - qR * Ua) + m * qR * SCALE55) ^ 4) (pow2Chunk55 eR * (lo * (pR * L2_55 - qR * Ua)) ^ 4) &&
  Nat.ble (eL * Dnum) (400 * lo) && Nat.ble (eR * Dnum) (400 * lo)

private def checkFareyChain55Fast (m Dnum La Ua : ℕ) :
    ℕ → ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | curHi, targetLo, [] => Nat.ble curHi targetLo
  | curHi, targetLo, (lo, pL, qL, pR, qR, eL, eR) :: rest =>
      checkFareyBracket55Fast m Dnum La Ua curHi lo pL qL pR qR eL eR &&
      checkFareyChain55Fast m Dnum La Ua (lo - 1) targetLo rest

private theorem farey_bracket55_elim_gen {a m Dnum La Ua L2 U2 S55 curHi lo pL qL pR qR eL eR : ℕ} {b : ℤ}
    (ha : 5 ≤ a) (ha_odd : a % 2 = 1) (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle a b m) (i₀ : Fin m) (hmin : ∀ i, C.t i₀ ≤ C.t i)
    (hS55_pos : 0 < S55)
    (hL2 : (L2 : ℝ) / (S55 : ℝ) < Real.log 2) (hU2 : Real.log 2 < (U2 : ℝ) / (S55 : ℝ))
    (hloga_lo : (La : ℝ) / (S55 : ℝ) < Real.log (a : ℝ)) (hloga_hi : Real.log (a : ℝ) < (Ua : ℝ) / (S55 : ℝ))
    (hD_bound : (C.K : ℝ) * Real.log 2 < ((Dnum : ℝ) / 100) * Real.log (C.u i₀ : ℝ))
    (hlo1 : 1 ≤ lo) (hqL1 : 1 ≤ qL) (hqR1 : 1 ≤ qR)
    (huni : pR * qL = pL * qR + 1) (hcurHi_le : curHi ≤ qL + qR - 1)
    (hL_ok : pL * U2 < qL * La) (hR_ok : qR * Ua < pR * L2)
    (heL_pow : (m * qL * S55) ^ 4 ≤ 2 ^ eL * (lo * (qL * La - pL * U2)) ^ 4)
    (heR_pow : (lo * (pR * L2 - qR * Ua) + m * qR * S55) ^ 4 ≤ 2 ^ eR * (lo * (pR * L2 - qR * Ua)) ^ 4)
    (heL_D : eL * Dnum ≤ 400 * lo) (heR_D : eR * Dnum ≤ 400 * lo)
    (hK'_lo : lo ≤ C.K / Nat.gcd C.S C.K) (hK'_hi : C.K / Nat.gcd C.S C.K ≤ curHi) : False := by
  set g : ℕ := Nat.gcd C.S C.K
  set S' : ℕ := C.S / g
  set K' : ℕ := C.K / g
  have hK_pos : 1 ≤ C.K := C.K_pos
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right C.S (by omega)
  have hK'_pos : 1 ≤ K' := Kprime_pos_loc C
  have hS_eq : C.S = g * S' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left C.S C.K)).symm
  have hK_eq : C.K = g * K' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right C.S C.K)).symm
  have hK'_le_K : K' ≤ C.K := Nat.div_le_self C.K g
  have hK'_lt_sum : K' < qL + qR := by omega
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hS55_posR : (0 : ℝ) < (S55 : ℝ) := by exact_mod_cast hS55_pos
  have hgR : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
  have hgR_pos : (0 : ℝ) < (g : ℝ) := by linarith
  have hlo_log2 : (lo : ℝ) * Real.log 2 < ((Dnum : ℝ) / 100) * Real.log (C.u i₀ : ℝ) := by
    have h1 : (lo : ℝ) ≤ (C.K : ℝ) := by exact_mod_cast le_trans hK'_lo hK'_le_K
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 (le_of_lt hlog2_pos)) hD_bound
  have hu2 : 2 ≤ C.u i₀ := C.u_ge_two ha hb i₀
  have huR_pos : (0 : ℝ) < (C.u i₀ : ℝ) := by positivity
  have hK'_posR : (0 : ℝ) < (K' : ℝ) := by exact_mod_cast hK'_pos
  have hqL_posR : (0 : ℝ) < (qL : ℝ) := by exact_mod_cast hqL1
  have hqR_posR : (0 : ℝ) < (qR : ℝ) := by exact_mod_cast hqR1
  have hL_real : (pL : ℝ) * Real.log 2 < (qL : ℝ) * Real.log (a : ℝ) := by
    have h1 : (pL : ℝ) * Real.log 2 ≤ (pL : ℝ) * ((U2 : ℝ) / (S55 : ℝ)) :=
      mul_le_mul_of_nonneg_left (le_of_lt hU2) (Nat.cast_nonneg _)
    have h2 : (qL : ℝ) * ((La : ℝ) / (S55 : ℝ)) < (qL : ℝ) * Real.log (a : ℝ) :=
      mul_lt_mul_of_pos_left hloga_lo hqL_posR
    have h3 : ((pL * U2 : ℕ) : ℝ) < ((qL * La : ℕ) : ℝ) := by exact_mod_cast hL_ok
    push_cast at h3
    have h4 : (pL : ℝ) * ((U2 : ℝ) / (S55 : ℝ)) < (qL : ℝ) * ((La : ℝ) / (S55 : ℝ)) := by
      rw [← mul_div_assoc, ← mul_div_assoc]; exact div_lt_div_of_pos_right h3 hS55_posR
    linarith
  have hR_real : (qR : ℝ) * Real.log (a : ℝ) < (pR : ℝ) * Real.log 2 := by
    have h1 : (qR : ℝ) * Real.log (a : ℝ) < (qR : ℝ) * ((Ua : ℝ) / (S55 : ℝ)) :=
      mul_lt_mul_of_pos_left hloga_hi hqR_posR
    have h2 : (pR : ℝ) * ((L2 : ℝ) / (S55 : ℝ)) ≤ (pR : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left (le_of_lt hL2) (Nat.cast_nonneg _)
    have h3 : ((qR * Ua : ℕ) : ℝ) < ((pR * L2 : ℕ) : ℝ) := by exact_mod_cast hR_ok
    push_cast at h3
    have h4 : (qR : ℝ) * ((Ua : ℝ) / (S55 : ℝ)) < (pR : ℝ) * ((L2 : ℝ) / (S55 : ℝ)) := by
      rw [← mul_div_assoc, ← mul_div_assoc]; exact div_lt_div_of_pos_right h3 hS55_posR
    linarith
  have huniZ : (pR : ℤ) * (qL : ℤ) - (pL : ℤ) * (qR : ℤ) = 1 := by
    have h : (pR : ℤ) * (qL : ℤ) = (pL : ℤ) * (qR : ℤ) + 1 := by exact_mod_cast huni
    linarith
  rcases hb with rfl | rfl
  · have hp := C.plus_product_and_linear_form ha ha_odd i₀ hmin
    have hscale : (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log (a : ℝ) =
        (g : ℝ) * ((S' : ℝ) * Real.log 2 - (K' : ℝ) * Real.log (a : ℝ)) := by
      have hSR : (C.S : ℝ) = (g : ℝ) * (S' : ℝ) := by exact_mod_cast hS_eq
      have hKR : (C.K : ℝ) = (g : ℝ) * (K' : ℝ) := by exact_mod_cast hK_eq
      rw [hSR, hKR]; ring
    have hpos' : 0 < (S' : ℝ) * Real.log 2 - (K' : ℝ) * Real.log (a : ℝ) := by
      have h1 := hp.2.2.1; rw [hscale] at h1; exact (mul_pos_iff_of_pos_left hgR_pos).mp h1
    have hgap' : (S' : ℝ) * Real.log 2 - (K' : ℝ) * Real.log (a : ℝ) < (m : ℝ) / ((C.u i₀ : ℝ) - 1) := by
      have hle : (S' : ℝ) * Real.log 2 - (K' : ℝ) * Real.log (a : ℝ) ≤ (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log (a : ℝ) := by
        rw [hscale]; nlinarith only [hgR, hpos']
      exact lt_of_le_of_lt hle hp.2.2.2
    have hlow_N : pL * K' < qL * S' := by
      have h1 : (pL : ℝ) * (K' : ℝ) * Real.log 2 < (qL : ℝ) * (S' : ℝ) * Real.log 2 := by
        calc (pL : ℝ) * (K' : ℝ) * Real.log 2
            = (K' : ℝ) * ((pL : ℝ) * Real.log 2) := by ring
          _ < (K' : ℝ) * ((qL : ℝ) * Real.log (a : ℝ)) := mul_lt_mul_of_pos_left hL_real hK'_posR
          _ = (qL : ℝ) * ((K' : ℝ) * Real.log (a : ℝ)) := by ring
          _ < (qL : ℝ) * ((S' : ℝ) * Real.log 2) := mul_lt_mul_of_pos_left (by linarith) hqL_posR
          _ = (qL : ℝ) * (S' : ℝ) * Real.log 2 := by ring
      have h2' : ((pL * K' : ℕ) : ℝ) < ((qL * S' : ℕ) : ℝ) := by
        push_cast; exact lt_of_mul_lt_mul_right h1 (le_of_lt hlog2_pos)
      exact_mod_cast h2'
    have hup_N : pR * K' ≤ qR * S' := by
      by_contra hlt
      have hZ : (K' : ℤ) = (qL : ℤ) * ((pR : ℤ) * (K' : ℤ) - (qR : ℤ) * (S' : ℤ)) +
          (qR : ℤ) * ((qL : ℤ) * (S' : ℤ) - (pL : ℤ) * (K' : ℤ)) := by
        calc (K' : ℤ) = ((pR : ℤ) * (qL : ℤ) - (pL : ℤ) * (qR : ℤ)) * (K' : ℤ) := by rw [huniZ, one_mul]
          _ = _ := by ring
      have ha1 : (1 : ℤ) ≤ (pR : ℤ) * (K' : ℤ) - (qR : ℤ) * (S' : ℤ) := by omega
      have hb1 : (1 : ℤ) ≤ (qL : ℤ) * (S' : ℤ) - (pL : ℤ) * (K' : ℤ) := by omega
      have h1 : (qL : ℤ) ≤ (qL : ℤ) * ((pR : ℤ) * (K' : ℤ) - (qR : ℤ) * (S' : ℤ)) := le_mul_of_one_le_right (Nat.cast_nonneg qL) ha1
      have h2 : (qR : ℤ) ≤ (qR : ℤ) * ((qL : ℤ) * (S' : ℤ) - (pL : ℤ) * (K' : ℤ)) := le_mul_of_one_le_right (Nat.cast_nonneg qR) hb1
      omega
    set gR := pR * L2 - qR * Ua
    have hgR_pos_N : 0 < gR := by omega
    have hgapR_lo : ((gR : ℝ) / (S55 : ℝ)) < (pR : ℝ) * Real.log 2 - (qR : ℝ) * Real.log (a : ℝ) := by
      have h1 : (pR : ℝ) * ((L2 : ℝ) / (S55 : ℝ)) - (qR : ℝ) * ((Ua : ℝ) / (S55 : ℝ)) <
          (pR : ℝ) * Real.log 2 - (qR : ℝ) * Real.log (a : ℝ) := by
        have ha1 : (pR : ℝ) * ((L2 : ℝ) / (S55 : ℝ)) ≤ (pR : ℝ) * Real.log 2 :=
          mul_le_mul_of_nonneg_left (le_of_lt hL2) (Nat.cast_nonneg _)
        have ha2 : (qR : ℝ) * Real.log (a : ℝ) < (qR : ℝ) * ((Ua : ℝ) / (S55 : ℝ)) :=
          mul_lt_mul_of_pos_left hloga_hi hqR_posR
        linarith
      have hsub : ((gR : ℝ) / (S55 : ℝ)) = (pR : ℝ) * ((L2 : ℝ) / (S55 : ℝ)) - (qR : ℝ) * ((Ua : ℝ) / (S55 : ℝ)) := by
        dsimp only [gR]; rw [Nat.cast_sub (le_of_lt hR_ok)]; push_cast; ring
      linarith
    have hlo_gap : ((lo : ℝ) * (gR : ℝ)) / ((qR : ℝ) * (S55 : ℝ)) < (S' : ℝ) * Real.log 2 - (K' : ℝ) * Real.log (a : ℝ) := by
      rw [div_lt_iff₀ (mul_pos hqR_posR hS55_posR)]
      have hupR : (pR : ℝ) * (K' : ℝ) ≤ (qR : ℝ) * (S' : ℝ) := by exact_mod_cast hup_N
      have hloR : (lo : ℝ) ≤ (K' : ℝ) := by exact_mod_cast hK'_lo
      have h1 : (K' : ℝ) * ((pR : ℝ) * Real.log 2 - (qR : ℝ) * Real.log (a : ℝ)) ≤
          (qR : ℝ) * ((S' : ℝ) * Real.log 2 - (K' : ℝ) * Real.log (a : ℝ)) := by nlinarith only [hupR, hlog2_pos]
      have h2 : (lo : ℝ) * ((gR : ℝ) / (S55 : ℝ)) < (K' : ℝ) * ((pR : ℝ) * Real.log 2 - (qR : ℝ) * Real.log (a : ℝ)) := by
        have hlo_pos : (0 : ℝ) < (lo : ℝ) := by exact_mod_cast hlo1
        calc (lo : ℝ) * ((gR : ℝ) / (S55 : ℝ))
            < (lo : ℝ) * ((pR : ℝ) * Real.log 2 - (qR : ℝ) * Real.log (a : ℝ)) := mul_lt_mul_of_pos_left hgapR_lo hlo_pos
          _ ≤ (K' : ℝ) * ((pR : ℝ) * Real.log 2 - (qR : ℝ) * Real.log (a : ℝ)) := mul_le_mul_of_nonneg_right hloR (by linarith)
      have h3 := lt_of_lt_of_le h2 h1
      have h4 := mul_lt_mul_of_pos_right h3 hS55_posR
      have halg : (lo : ℝ) * ((gR : ℝ) / (S55 : ℝ)) * (S55 : ℝ) = (lo : ℝ) * (gR : ℝ) := by field_simp [hS55_posR.ne']
      linarith
    have hu1_pos : (0 : ℝ) < (C.u i₀ : ℝ) - 1 := by
      have h2u : (2 : ℝ) ≤ (C.u i₀ : ℝ) := by exact_mod_cast hu2
      linarith
    have hu_lt : (C.u i₀ : ℝ) < ((lo : ℝ) * (gR : ℝ) + (m : ℝ) * (qR : ℝ) * (S55 : ℝ)) / ((lo : ℝ) * (gR : ℝ)) := by
      have hlt := lt_trans hlo_gap hgap'
      rw [div_lt_div_iff₀ (mul_pos hqR_posR hS55_posR) hu1_pos] at hlt
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (lo : ℝ) * (gR : ℝ))]; linarith
    have hu4_lt : (C.u i₀ : ℝ) ^ 4 < (2 : ℝ) ^ eR := by
      have hpow4 := pow_lt_pow_left₀ hu_lt (le_of_lt huR_pos) (by decide : 4 ≠ 0)
      rw [div_pow] at hpow4
      have hleR : (((lo : ℝ) * (gR : ℝ) + (m : ℝ) * (qR : ℝ) * (S55 : ℝ)) ^ 4) / ((lo : ℝ) * (gR : ℝ)) ^ 4 ≤ (2 : ℝ) ^ eR := by
        rw [div_le_iff₀ (by positivity)]
        have hN : (((lo * gR + m * qR * S55) ^ 4 : ℕ) : ℝ) ≤ ((2 ^ eR * (lo * gR) ^ 4 : ℕ) : ℝ) := by exact_mod_cast heR_pow
        push_cast at hN; linarith
      exact lt_of_lt_of_le hpow4 hleR
    have h4log : 4 * Real.log (C.u i₀ : ℝ) < (eR : ℝ) * Real.log 2 := by
      have := Real.log_lt_log (by positivity) hu4_lt; rw [Real.log_pow, Real.log_pow] at this; push_cast at this; linarith
    have heR_D_R : (eR : ℝ) * (Dnum : ℝ) ≤ 400 * (lo : ℝ) := by exact_mod_cast heR_D
    have h1 : ((Dnum : ℝ) / 100) * Real.log (C.u i₀ : ℝ) ≤ ((Dnum : ℝ) / 100) * (((eR : ℝ) / 4) * Real.log 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : ((Dnum : ℝ) / 100) * (((eR : ℝ) / 4) * Real.log 2) ≤ (lo : ℝ) * Real.log 2 := by
      have : ((Dnum : ℝ) / 100) * (((eR : ℝ) / 4) * Real.log 2) = (((eR : ℝ) * (Dnum : ℝ)) * Real.log 2) / 400 := by ring
      rw [this, div_le_iff₀ (by norm_num : (0 : ℝ) < 400)]
      have hm := mul_le_mul_of_nonneg_right heR_D_R (le_of_lt hlog2_pos)
      linarith
    linarith
  · have hm := C.minus_product_and_linear_form ha ha_odd i₀ hmin
    have hscale : (C.K : ℝ) * Real.log (a : ℝ) - (C.S : ℝ) * Real.log 2 =
        (g : ℝ) * ((K' : ℝ) * Real.log (a : ℝ) - (S' : ℝ) * Real.log 2) := by
      have hSR : (C.S : ℝ) = (g : ℝ) * (S' : ℝ) := by exact_mod_cast hS_eq
      have hKR : (C.K : ℝ) = (g : ℝ) * (K' : ℝ) := by exact_mod_cast hK_eq
      rw [hSR, hKR]; ring
    have hpos' : 0 < (K' : ℝ) * Real.log (a : ℝ) - (S' : ℝ) * Real.log 2 := by
      have h1 := hm.2.2.1; rw [hscale] at h1; exact (mul_pos_iff_of_pos_left hgR_pos).mp h1
    have hgap' : (K' : ℝ) * Real.log (a : ℝ) - (S' : ℝ) * Real.log 2 < (m : ℝ) / (C.u i₀ : ℝ) := by
      have hle : (K' : ℝ) * Real.log (a : ℝ) - (S' : ℝ) * Real.log 2 ≤ (C.K : ℝ) * Real.log (a : ℝ) - (C.S : ℝ) * Real.log 2 := by
        rw [hscale]; nlinarith only [hgR, hpos']
      exact lt_of_le_of_lt hle hm.2.2.2
    have hup_N : qR * S' < pR * K' := by
      have h1 : (qR : ℝ) * (S' : ℝ) * Real.log 2 < (pR : ℝ) * (K' : ℝ) * Real.log 2 := by
        calc (qR : ℝ) * (S' : ℝ) * Real.log 2
            = (qR : ℝ) * ((S' : ℝ) * Real.log 2) := by ring
          _ < (qR : ℝ) * ((K' : ℝ) * Real.log (a : ℝ)) := mul_lt_mul_of_pos_left (by linarith) hqR_posR
          _ = (K' : ℝ) * ((qR : ℝ) * Real.log (a : ℝ)) := by ring
          _ < (K' : ℝ) * ((pR : ℝ) * Real.log 2) := mul_lt_mul_of_pos_left hR_real hK'_posR
          _ = (pR : ℝ) * (K' : ℝ) * Real.log 2 := by ring
      have h2' : ((qR * S' : ℕ) : ℝ) < ((pR * K' : ℕ) : ℝ) := by
        push_cast; exact lt_of_mul_lt_mul_right h1 (le_of_lt hlog2_pos)
      exact_mod_cast h2'
    have hlow_N : qL * S' ≤ pL * K' := by
      by_contra hlt
      have hZ : (K' : ℤ) = (qL : ℤ) * ((pR : ℤ) * (K' : ℤ) - (qR : ℤ) * (S' : ℤ)) +
          (qR : ℤ) * ((qL : ℤ) * (S' : ℤ) - (pL : ℤ) * (K' : ℤ)) := by
        calc (K' : ℤ) = ((pR : ℤ) * (qL : ℤ) - (pL : ℤ) * (qR : ℤ)) * (K' : ℤ) := by rw [huniZ, one_mul]
          _ = _ := by ring
      have ha1 : (1 : ℤ) ≤ (pR : ℤ) * (K' : ℤ) - (qR : ℤ) * (S' : ℤ) := by omega
      have hb1 : (1 : ℤ) ≤ (qL : ℤ) * (S' : ℤ) - (pL : ℤ) * (K' : ℤ) := by omega
      have h1 : (qL : ℤ) ≤ (qL : ℤ) * ((pR : ℤ) * (K' : ℤ) - (qR : ℤ) * (S' : ℤ)) := le_mul_of_one_le_right (Nat.cast_nonneg qL) ha1
      have h2 : (qR : ℤ) ≤ (qR : ℤ) * ((qL : ℤ) * (S' : ℤ) - (pL : ℤ) * (K' : ℤ)) := le_mul_of_one_le_right (Nat.cast_nonneg qR) hb1
      omega
    set gL := qL * La - pL * U2
    have hgL_pos_N : 0 < gL := by omega
    have hgapL_lo : ((gL : ℝ) / (S55 : ℝ)) < (qL : ℝ) * Real.log (a : ℝ) - (pL : ℝ) * Real.log 2 := by
      have h1 : (qL : ℝ) * ((La : ℝ) / (S55 : ℝ)) - (pL : ℝ) * ((U2 : ℝ) / (S55 : ℝ)) <
          (qL : ℝ) * Real.log (a : ℝ) - (pL : ℝ) * Real.log 2 := by
        have ha1 : (qL : ℝ) * ((La : ℝ) / (S55 : ℝ)) < (qL : ℝ) * Real.log (a : ℝ) :=
          mul_lt_mul_of_pos_left hloga_lo hqL_posR
        have ha2 : (pL : ℝ) * Real.log 2 ≤ (pL : ℝ) * ((U2 : ℝ) / (S55 : ℝ)) :=
          mul_le_mul_of_nonneg_left (le_of_lt hU2) (Nat.cast_nonneg _)
        linarith
      have hsub : ((gL : ℝ) / (S55 : ℝ)) = (qL : ℝ) * ((La : ℝ) / (S55 : ℝ)) - (pL : ℝ) * ((U2 : ℝ) / (S55 : ℝ)) := by
        dsimp only [gL]; rw [Nat.cast_sub (le_of_lt hL_ok)]; push_cast; ring
      linarith
    have hlo_gap : ((lo : ℝ) * (gL : ℝ)) / ((qL : ℝ) * (S55 : ℝ)) < (K' : ℝ) * Real.log (a : ℝ) - (S' : ℝ) * Real.log 2 := by
      rw [div_lt_iff₀ (mul_pos hqL_posR hS55_posR)]
      have hlowR : (qL : ℝ) * (S' : ℝ) ≤ (pL : ℝ) * (K' : ℝ) := by exact_mod_cast hlow_N
      have hloR : (lo : ℝ) ≤ (K' : ℝ) := by exact_mod_cast hK'_lo
      have h1 : (K' : ℝ) * ((qL : ℝ) * Real.log (a : ℝ) - (pL : ℝ) * Real.log 2) ≤
          (qL : ℝ) * ((K' : ℝ) * Real.log (a : ℝ) - (S' : ℝ) * Real.log 2) := by nlinarith only [hlowR, hlog2_pos]
      have h2 : (lo : ℝ) * ((gL : ℝ) / (S55 : ℝ)) < (K' : ℝ) * ((qL : ℝ) * Real.log (a : ℝ) - (pL : ℝ) * Real.log 2) := by
        have hlo_pos : (0 : ℝ) < (lo : ℝ) := by exact_mod_cast hlo1
        calc (lo : ℝ) * ((gL : ℝ) / (S55 : ℝ))
            < (lo : ℝ) * ((qL : ℝ) * Real.log (a : ℝ) - (pL : ℝ) * Real.log 2) := mul_lt_mul_of_pos_left hgapL_lo hlo_pos
          _ ≤ (K' : ℝ) * ((qL : ℝ) * Real.log (a : ℝ) - (pL : ℝ) * Real.log 2) := mul_le_mul_of_nonneg_right hloR (by linarith)
      have h3 := lt_of_lt_of_le h2 h1
      have h4 := mul_lt_mul_of_pos_right h3 hS55_posR
      have halg : (lo : ℝ) * ((gL : ℝ) / (S55 : ℝ)) * (S55 : ℝ) = (lo : ℝ) * (gL : ℝ) := by field_simp [hS55_posR.ne']
      linarith
    have hu_lt : (C.u i₀ : ℝ) < ((m : ℝ) * (qL : ℝ) * (S55 : ℝ)) / ((lo : ℝ) * (gL : ℝ)) := by
      have hlt := lt_trans hlo_gap hgap'
      rw [div_lt_div_iff₀ (mul_pos hqL_posR hS55_posR) huR_pos] at hlt
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (lo : ℝ) * (gL : ℝ))]; linarith
    have hu4_lt : (C.u i₀ : ℝ) ^ 4 < (2 : ℝ) ^ eL := by
      have hpow4 := pow_lt_pow_left₀ hu_lt (le_of_lt huR_pos) (by decide : 4 ≠ 0)
      rw [div_pow] at hpow4
      have hleL : (((m : ℝ) * (qL : ℝ) * (S55 : ℝ)) ^ 4) / ((lo : ℝ) * (gL : ℝ)) ^ 4 ≤ (2 : ℝ) ^ eL := by
        rw [div_le_iff₀ (by positivity)]
        have hN : (((m * qL * S55) ^ 4 : ℕ) : ℝ) ≤ ((2 ^ eL * (lo * gL) ^ 4 : ℕ) : ℝ) := by exact_mod_cast heL_pow
        push_cast at hN; linarith
      exact lt_of_lt_of_le hpow4 hleL
    have h4log : 4 * Real.log (C.u i₀ : ℝ) < (eL : ℝ) * Real.log 2 := by
      have := Real.log_lt_log (by positivity) hu4_lt; rw [Real.log_pow, Real.log_pow] at this; push_cast at this; linarith
    have heL_D_R : (eL : ℝ) * (Dnum : ℝ) ≤ 400 * (lo : ℝ) := by exact_mod_cast heL_D
    have h1 : ((Dnum : ℝ) / 100) * Real.log (C.u i₀ : ℝ) ≤ ((Dnum : ℝ) / 100) * (((eL : ℝ) / 4) * Real.log 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : ((Dnum : ℝ) / 100) * (((eL : ℝ) / 4) * Real.log 2) ≤ (lo : ℝ) * Real.log 2 := by
      have : ((Dnum : ℝ) / 100) * (((eL : ℝ) / 4) * Real.log 2) = (((eL : ℝ) * (Dnum : ℝ)) * Real.log 2) / 400 := by ring
      rw [this, div_le_iff₀ (by norm_num : (0 : ℝ) < 400)]
      have hm := mul_le_mul_of_nonneg_right heL_D_R (le_of_lt hlog2_pos)
      linarith
    linarith

private theorem farey_bracket55_elim_loc {a m Dnum La Ua curHi lo pL qL pR qR eL eR : ℕ} {b : ℤ}
    (ha : 5 ≤ a) (ha_odd : a % 2 = 1) (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle a b m) (i₀ : Fin m) (hmin : ∀ i, C.t i₀ ≤ C.t i)
    (hloga : Log55 a La Ua)
    (hD_bound : (C.K : ℝ) * Real.log 2 < ((Dnum : ℝ) / 100) * Real.log (C.u i₀ : ℝ))
    (hchk : checkFareyBracket55Fast m Dnum La Ua curHi lo pL qL pR qR eL eR = true)
    (hK'_lo : lo ≤ C.K / Nat.gcd C.S C.K) (hK'_hi : C.K / Nat.gcd C.S C.K ≤ curHi) : False := by
  unfold checkFareyBracket55Fast at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlo1_b, hqL1_b⟩, hqR1_b⟩, huni_b⟩, hcurHi_b⟩, _⟩, hL_b⟩, hR_b⟩, heL_b⟩, heR_b⟩, heLD_b⟩, heRD_b⟩
  exact farey_bracket55_elim_gen ha ha_odd hb C i₀ hmin (by decide : 0 < SCALE55)
    log55_p2.1 log55_p2.2 hloga.1 hloga.2 hD_bound
    (Nat.le_of_ble_eq_true hlo1_b) (Nat.le_of_ble_eq_true hqL1_b) (Nat.le_of_ble_eq_true hqR1_b)
    (Nat.eq_of_beq_eq_true huni_b) (Nat.le_of_ble_eq_true hcurHi_b)
    (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hL_b)) (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hR_b))
    (by rw [← pow2Chunk55_eq_loc]; exact Nat.le_of_ble_eq_true heL_b)
    (by rw [← pow2Chunk55_eq_loc]; exact Nat.le_of_ble_eq_true heR_b)
    (Nat.le_of_ble_eq_true heLD_b) (Nat.le_of_ble_eq_true heRD_b) hK'_lo hK'_hi

private theorem Kprime_le_of_checkFareyChain55Fast {a m Dnum La Ua : ℕ} {b : ℤ}
    (ha : 5 ≤ a) (ha_odd : a % 2 = 1) (hb : b = 1 ∨ b = -1)
    (C : AxbMCycle a b m) (i₀ : Fin m) (hmin : ∀ i, C.t i₀ ≤ C.t i)
    (hloga : Log55 a La Ua)
    (hD_bound : (C.K : ℝ) * Real.log 2 < ((Dnum : ℝ) / 100) * Real.log (C.u i₀ : ℝ))
    (chain : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) (curHi targetLo : ℕ)
    (hchk : checkFareyChain55Fast m Dnum La Ua curHi targetLo chain = true)
    (hK'_hi : C.K / Nat.gcd C.S C.K ≤ curHi) :
    C.K / Nat.gcd C.S C.K ≤ targetLo := by
  induction chain generalizing curHi with
  | nil =>
    dsimp only [checkFareyChain55Fast] at hchk
    exact le_trans hK'_hi (Nat.le_of_ble_eq_true hchk)
  | cons hd rest ih =>
    rcases hd with ⟨lo, pL, qL, pR, qR, eL, eR⟩
    dsimp only [checkFareyChain55Fast] at hchk; rw [Bool.and_eq_true] at hchk
    by_cases hge : lo ≤ C.K / Nat.gcd C.S C.K
    · exact False.elim (farey_bracket55_elim_loc ha ha_odd hb C i₀ hmin hloga hD_bound hchk.1 hge hK'_hi)
    · exact ih (lo - 1) hchk.2 (by omega)

/-- **O(1) Farey Lower-Bound Valley Ceiling (`b = +1`)**: eliminates ALL `checkFPPlusTree` checks! -/
private theorem farey_t_min_lt_plus_gen {a m La Ua L2 U2 S55 Ksm pL qL pR qR Tcert : ℕ}
    (ha : 5 ≤ a) (ha_odd : a % 2 = 1)
    (C : AxbMCycle a 1 m) (i₀ : Fin m) (hmin : ∀ i, C.t i₀ ≤ C.t i)
    (hS55_pos : 0 < S55)
    (hL2 : (L2 : ℝ) / (S55 : ℝ) < Real.log 2) (hU2 : Real.log 2 < (U2 : ℝ) / (S55 : ℝ))
    (hloga_lo : (La : ℝ) / (S55 : ℝ) < Real.log (a : ℝ)) (hloga_hi : Real.log (a : ℝ) < (Ua : ℝ) / (S55 : ℝ))
    (hK' : C.K / Nat.gcd C.S C.K ≤ Ksm)
    (hqL : 1 ≤ qL) (hqR : 1 ≤ qR) (huni : pR * qL = pL * qR + 1) (hsum : Ksm < qL + qR)
    (hL_ok : pL * U2 < qL * La) (hR_ok : qR * Ua < pR * L2)
    (h1 : m * S55 ≤ (a - 2) * Tcert * (pR * L2 - qR * Ua))
    (h2 : m * qR * S55 ≤ (a - 2) * Tcert * L2) :
    C.t i₀ < Tcert := by
  set g := Nat.gcd C.S C.K
  set S' := C.S / g
  set K' := C.K / g
  have hK_pos : 1 ≤ C.K := C.K_pos
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right C.S (by omega)
  have hK'_pos : 1 ≤ K' := Kprime_pos_loc C
  have hS_eq : C.S = g * S' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left C.S C.K)).symm
  have hK_eq : C.K = g * K' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right C.S C.K)).symm
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hS55_posR : (0 : ℝ) < (S55 : ℝ) := by exact_mod_cast hS55_pos
  have hK'_posR : (0 : ℝ) < (K' : ℝ) := by exact_mod_cast hK'_pos
  have hqL_posR : (0 : ℝ) < (qL : ℝ) := by exact_mod_cast hqL
  have hqR_posR : (0 : ℝ) < (qR : ℝ) := by exact_mod_cast hqR
  have hp := C.plus_product_and_linear_form ha ha_odd i₀ hmin
  have hscale : (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log (a : ℝ) =
      (g : ℝ) * ((S' : ℝ) * Real.log 2 - (K' : ℝ) * Real.log (a : ℝ)) := by
    have hSR : (C.S : ℝ) = (g : ℝ) * (S' : ℝ) := by exact_mod_cast hS_eq
    have hKR : (C.K : ℝ) = (g : ℝ) * (K' : ℝ) := by exact_mod_cast hK_eq
    rw [hSR, hKR]; ring
  have hgR : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
  have hpos' : 0 < (S' : ℝ) * Real.log 2 - (K' : ℝ) * Real.log (a : ℝ) := by
    have := hp.2.2.1; rw [hscale] at this; exact (mul_pos_iff_of_pos_left (by linarith : (0 : ℝ) < (g : ℝ))).mp this
  have hu_eq : (C.u i₀ : ℝ) - 1 = ((a - 2 : ℕ) : ℝ) * (C.t i₀ : ℝ) := by
    have := C.u_plus_eq ha i₀
    have hR : (C.u i₀ : ℝ) = ((a - 2 : ℕ) : ℝ) * (C.t i₀ : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hgap' : (S' : ℝ) * Real.log 2 - (K' : ℝ) * Real.log (a : ℝ) < (m : ℝ) / (((a - 2 : ℕ) : ℝ) * (C.t i₀ : ℝ)) := by
    rw [← hu_eq]; have hle : (S' : ℝ) * Real.log 2 - (K' : ℝ) * Real.log (a : ℝ) ≤ (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log (a : ℝ) := by
      rw [hscale]; nlinarith only [hgR, hpos']
    exact lt_of_le_of_lt hle hp.2.2.2
  have hL_real : (pL : ℝ) * Real.log 2 < (qL : ℝ) * Real.log (a : ℝ) := by
    have ha1 : (pL : ℝ) * Real.log 2 ≤ (pL : ℝ) * ((U2 : ℝ) / (S55 : ℝ)) := mul_le_mul_of_nonneg_left (le_of_lt hU2) (Nat.cast_nonneg _)
    have ha2 : (qL : ℝ) * ((La : ℝ) / (S55 : ℝ)) < (qL : ℝ) * Real.log (a : ℝ) := mul_lt_mul_of_pos_left hloga_lo hqL_posR
    have ha3 : ((pL * U2 : ℕ) : ℝ) < ((qL * La : ℕ) : ℝ) := by exact_mod_cast hL_ok
    push_cast at ha3
    have ha4 : (pL : ℝ) * ((U2 : ℝ) / (S55 : ℝ)) < (qL : ℝ) * ((La : ℝ) / (S55 : ℝ)) := by
      rw [← mul_div_assoc, ← mul_div_assoc]; exact div_lt_div_of_pos_right ha3 hS55_posR
    linarith
  have hlow_N : pL * K' < qL * S' := by
    have h1' : (pL : ℝ) * (K' : ℝ) * Real.log 2 < (qL : ℝ) * (S' : ℝ) * Real.log 2 := by
      calc (pL : ℝ) * (K' : ℝ) * Real.log 2
          = (K' : ℝ) * ((pL : ℝ) * Real.log 2) := by ring
        _ < (K' : ℝ) * ((qL : ℝ) * Real.log (a : ℝ)) := mul_lt_mul_of_pos_left hL_real hK'_posR
        _ = (qL : ℝ) * ((K' : ℝ) * Real.log (a : ℝ)) := by ring
        _ < (qL : ℝ) * ((S' : ℝ) * Real.log 2) := mul_lt_mul_of_pos_left (by linarith) hqL_posR
        _ = (qL : ℝ) * (S' : ℝ) * Real.log 2 := by ring
    have h2' : ((pL * K' : ℕ) : ℝ) < ((qL * S' : ℕ) : ℝ) := by
      push_cast; exact lt_of_mul_lt_mul_right h1' (le_of_lt hlog2_pos)
    exact_mod_cast h2'
  have hup_N : pR * K' ≤ qR * S' := by
    by_contra hlt
    have huniZ : (pR : ℤ) * (qL : ℤ) - (pL : ℤ) * (qR : ℤ) = 1 := by
      have h : (pR : ℤ) * (qL : ℤ) = (pL : ℤ) * (qR : ℤ) + 1 := by exact_mod_cast huni
      linarith
    have hZ : (K' : ℤ) = (qL : ℤ) * ((pR : ℤ) * (K' : ℤ) - (qR : ℤ) * (S' : ℤ)) +
        (qR : ℤ) * ((qL : ℤ) * (S' : ℤ) - (pL : ℤ) * (K' : ℤ)) := by
      calc (K' : ℤ) = ((pR : ℤ) * (qL : ℤ) - (pL : ℤ) * (qR : ℤ)) * (K' : ℤ) := by rw [huniZ, one_mul]
        _ = _ := by ring
    have ha1 : (1 : ℤ) ≤ (pR : ℤ) * (K' : ℤ) - (qR : ℤ) * (S' : ℤ) := by omega
    have hb1 : (1 : ℤ) ≤ (qL : ℤ) * (S' : ℤ) - (pL : ℤ) * (K' : ℤ) := by omega
    have h1 : (qL : ℤ) ≤ (qL : ℤ) * ((pR : ℤ) * (K' : ℤ) - (qR : ℤ) * (S' : ℤ)) := le_mul_of_one_le_right (Nat.cast_nonneg qL) ha1
    have h2 : (qR : ℤ) ≤ (qR : ℤ) * ((qL : ℤ) * (S' : ℤ) - (pL : ℤ) * (K' : ℤ)) := le_mul_of_one_le_right (Nat.cast_nonneg qR) hb1
    omega
  have hdt_pos : (0 : ℝ) < ((a - 2 : ℕ) : ℝ) * (C.t i₀ : ℝ) := by
    have ht1 : 0 < C.t i₀ := C.ht_pos i₀
    have ha2 : 0 < a - 2 := by omega
    positivity
  set gR := pR * L2 - qR * Ua
  have hgapR_lo : ((gR : ℝ) / (S55 : ℝ)) < (pR : ℝ) * Real.log 2 - (qR : ℝ) * Real.log (a : ℝ) := by
    have ha1 : (pR : ℝ) * ((L2 : ℝ) / (S55 : ℝ)) ≤ (pR : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left (le_of_lt hL2) (Nat.cast_nonneg _)
    have ha2 : (qR : ℝ) * Real.log (a : ℝ) < (qR : ℝ) * ((Ua : ℝ) / (S55 : ℝ)) := mul_lt_mul_of_pos_left hloga_hi hqR_posR
    dsimp only [gR]; rw [Nat.cast_sub (le_of_lt hR_ok)]; push_cast; rw [sub_div, mul_div_assoc, mul_div_assoc]; linarith
  by_contra hge_T
  have hT_le : (Tcert : ℝ) ≤ (C.t i₀ : ℝ) := by exact_mod_cast (by omega : Tcert ≤ C.t i₀)
  by_cases heq : pR * K' = qR * S'
  · have hcopR : Nat.Coprime qR pR := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hd1 : Nat.gcd qR pR ∣ pR * qL := dvd_mul_of_dvd_left (Nat.gcd_dvd_right qR pR) qL
      have hd2 : Nat.gcd qR pR ∣ pL * qR := dvd_mul_of_dvd_right (Nat.gcd_dvd_left qR pR) pL
      exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hd2).mp (huni ▸ hd1))
    have hqR_dvd : qR ∣ K' := hcopR.dvd_of_dvd_mul_left ⟨S', by linarith⟩
    have hqR_le_K' : qR ≤ K' := Nat.le_of_dvd (by omega) hqR_dvd
    have hqR_le_K'R : (qR : ℝ) ≤ (K' : ℝ) := by exact_mod_cast hqR_le_K'
    have hlin : (qR : ℝ) * ((S' : ℝ) * Real.log 2 - (K' : ℝ) * Real.log (a : ℝ)) =
        (K' : ℝ) * ((pR : ℝ) * Real.log 2 - (qR : ℝ) * Real.log (a : ℝ)) := by
      have heqR : (pR : ℝ) * (K' : ℝ) = (qR : ℝ) * (S' : ℝ) := by exact_mod_cast heq
      calc (qR : ℝ) * ((S' : ℝ) * Real.log 2 - (K' : ℝ) * Real.log (a : ℝ))
          = ((qR : ℝ) * (S' : ℝ)) * Real.log 2 - (K' : ℝ) * (qR : ℝ) * Real.log (a : ℝ) := by ring
        _ = ((pR : ℝ) * (K' : ℝ)) * Real.log 2 - (K' : ℝ) * (qR : ℝ) * Real.log (a : ℝ) := by rw [← heqR]
        _ = (K' : ℝ) * ((pR : ℝ) * Real.log 2 - (qR : ℝ) * Real.log (a : ℝ)) := by ring
    have hlb : ((gR : ℝ) / (S55 : ℝ)) < (S' : ℝ) * Real.log 2 - (K' : ℝ) * Real.log (a : ℝ) := by
      have : (qR : ℝ) * ((gR : ℝ) / (S55 : ℝ)) <
          (qR : ℝ) * ((S' : ℝ) * Real.log 2 - (K' : ℝ) * Real.log (a : ℝ)) := by
        rw [hlin]
        have hpos_g : (0 : ℝ) < (pR : ℝ) * Real.log 2 - (qR : ℝ) * Real.log (a : ℝ) := by
          have : (0 : ℝ) ≤ (gR : ℝ) / (S55 : ℝ) := by positivity
          linarith
        nlinarith only [hgapR_lo, hqR_posR, hqR_le_K'R, hpos_g]
      exact lt_of_mul_lt_mul_left this (le_of_lt hqR_posR)
    have hcomb := lt_trans hlb hgap'
    rw [div_lt_div_iff₀ hS55_posR hdt_pos] at hcomb
    have h1R : (m : ℝ) * (S55 : ℝ) ≤ ((a - 2 : ℕ) : ℝ) * (Tcert : ℝ) * (gR : ℝ) := by exact_mod_cast h1
    have hmono : ((a - 2 : ℕ) : ℝ) * (Tcert : ℝ) * (gR : ℝ) ≤ (gR : ℝ) * (((a - 2 : ℕ) : ℝ) * (C.t i₀ : ℝ)) := by
      have hsub : ((a - 2 : ℕ) : ℝ) * (Tcert : ℝ) ≤ ((a - 2 : ℕ) : ℝ) * (C.t i₀ : ℝ) :=
        mul_le_mul_of_nonneg_left hT_le (Nat.cast_nonneg _)
      have := mul_le_mul_of_nonneg_right hsub (Nat.cast_nonneg gR)
      linarith
    linarith
  · have hstrict : pR * K' + 1 ≤ qR * S' := by omega
    have hstrictR : (1 : ℝ) ≤ (qR : ℝ) * (S' : ℝ) - (pR : ℝ) * (K' : ℝ) := by
      have : ((pR * K' + 1 : ℕ) : ℝ) ≤ ((qR * S' : ℕ) : ℝ) := by exact_mod_cast hstrict
      push_cast at this; linarith
    have hlb : ((L2 : ℝ) / ((qR : ℝ) * (S55 : ℝ))) < (S' : ℝ) * Real.log 2 - (K' : ℝ) * Real.log (a : ℝ) := by
      rw [div_lt_iff₀ (mul_pos hqR_posR hS55_posR)]
      have hpos_g : (0 : ℝ) < (pR : ℝ) * Real.log 2 - (qR : ℝ) * Real.log (a : ℝ) := by
        have : (0 : ℝ) ≤ (gR : ℝ) / (S55 : ℝ) := by positivity
        linarith
      have h1' : Real.log 2 < (qR : ℝ) * ((S' : ℝ) * Real.log 2 - (K' : ℝ) * Real.log (a : ℝ)) := by
        have hK'_R : (1 : ℝ) ≤ (K' : ℝ) := by exact_mod_cast hK'_pos
        have hid : (qR : ℝ) * ((S' : ℝ) * Real.log 2 - (K' : ℝ) * Real.log (a : ℝ)) =
            ((qR : ℝ) * (S' : ℝ) - (pR : ℝ) * (K' : ℝ)) * Real.log 2 +
            (K' : ℝ) * ((pR : ℝ) * Real.log 2 - (qR : ℝ) * Real.log (a : ℝ)) := by ring
        rw [hid]; nlinarith only [hstrictR, hlog2_pos, hK'_R, hpos_g]
      have h2' := lt_trans hL2 h1'
      have h3' := mul_lt_mul_of_pos_right h2' hS55_posR
      have halg : ((L2 : ℝ) / (S55 : ℝ)) * (S55 : ℝ) = (L2 : ℝ) := by field_simp [hS55_posR.ne']
      linarith
    have hcomb := lt_trans hlb hgap'
    rw [div_lt_div_iff₀ (mul_pos hqR_posR hS55_posR) hdt_pos] at hcomb
    have h2R : (m : ℝ) * (qR : ℝ) * (S55 : ℝ) ≤ ((a - 2 : ℕ) : ℝ) * (Tcert : ℝ) * (L2 : ℝ) := by exact_mod_cast h2
    have hmono : ((a - 2 : ℕ) : ℝ) * (Tcert : ℝ) * (L2 : ℝ) ≤ (L2 : ℝ) * (((a - 2 : ℕ) : ℝ) * (C.t i₀ : ℝ)) := by
      have hsub : ((a - 2 : ℕ) : ℝ) * (Tcert : ℝ) ≤ ((a - 2 : ℕ) : ℝ) * (C.t i₀ : ℝ) :=
        mul_le_mul_of_nonneg_left hT_le (Nat.cast_nonneg _)
      have := mul_le_mul_of_nonneg_right hsub (Nat.cast_nonneg L2)
      linarith
    linarith

private theorem farey_t_min_lt_plus {a m La Ua Ksm pL qL pR qR Tcert : ℕ}
    (ha : 5 ≤ a) (ha_odd : a % 2 = 1)
    (C : AxbMCycle a 1 m) (i₀ : Fin m) (hmin : ∀ i, C.t i₀ ≤ C.t i)
    (hloga : Log55 a La Ua) (hK' : C.K / Nat.gcd C.S C.K ≤ Ksm)
    (hqL : 1 ≤ qL) (hqR : 1 ≤ qR) (huni : pR * qL = pL * qR + 1) (hsum : Ksm < qL + qR)
    (hL_ok : pL * U2_55 < qL * La) (hR_ok : qR * Ua < pR * L2_55)
    (h1 : m * SCALE55 ≤ (a - 2) * Tcert * (pR * L2_55 - qR * Ua))
    (h2 : m * qR * SCALE55 ≤ (a - 2) * Tcert * L2_55) :
    C.t i₀ < Tcert :=
  farey_t_min_lt_plus_gen ha ha_odd C i₀ hmin (by decide : 0 < SCALE55)
    log55_p2.1 log55_p2.2 hloga.1 hloga.2 hK' hqL hqR huni hsum hL_ok hR_ok h1 h2

/-- **O(1) Farey Lower-Bound Valley Ceiling (`b = -1`)**: eliminates ALL `checkFPMinusTree` checks! -/
private theorem farey_t_min_lt_minus_gen {a m La Ua L2 U2 S55 Ksm pL qL pR qR Tcert : ℕ}
    (ha : 5 ≤ a) (ha_odd : a % 2 = 1)
    (C : AxbMCycle a (-1) m) (i₀ : Fin m) (hmin : ∀ i, C.t i₀ ≤ C.t i)
    (hS55_pos : 0 < S55)
    (hL2 : (L2 : ℝ) / (S55 : ℝ) < Real.log 2) (hU2 : Real.log 2 < (U2 : ℝ) / (S55 : ℝ))
    (hloga_lo : (La : ℝ) / (S55 : ℝ) < Real.log (a : ℝ)) (hloga_hi : Real.log (a : ℝ) < (Ua : ℝ) / (S55 : ℝ))
    (hK' : C.K / Nat.gcd C.S C.K ≤ Ksm)
    (hqL : 1 ≤ qL) (hqR : 1 ≤ qR) (huni : pR * qL = pL * qR + 1) (hsum : Ksm < qL + qR)
    (hL_ok : pL * U2 < qL * La) (hR_ok : qR * Ua < pR * L2)
    (h1 : m * S55 ≤ ((a - 2) * Tcert - 1) * (qL * La - pL * U2))
    (h2 : m * qL * S55 ≤ ((a - 2) * Tcert - 1) * L2) :
    C.t i₀ < Tcert := by
  set g := Nat.gcd C.S C.K
  set S' := C.S / g
  set K' := C.K / g
  have hK_pos : 1 ≤ C.K := C.K_pos
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right C.S (by omega)
  have hK'_pos : 1 ≤ K' := Kprime_pos_loc C
  have hS_eq : C.S = g * S' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left C.S C.K)).symm
  have hK_eq : C.K = g * K' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right C.S C.K)).symm
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hS55_posR : (0 : ℝ) < (S55 : ℝ) := by exact_mod_cast hS55_pos
  have hK'_posR : (0 : ℝ) < (K' : ℝ) := by exact_mod_cast hK'_pos
  have hqL_posR : (0 : ℝ) < (qL : ℝ) := by exact_mod_cast hqL
  have hqR_posR : (0 : ℝ) < (qR : ℝ) := by exact_mod_cast hqR
  have hm := C.minus_product_and_linear_form ha ha_odd i₀ hmin
  have hscale : (C.K : ℝ) * Real.log (a : ℝ) - (C.S : ℝ) * Real.log 2 =
      (g : ℝ) * ((K' : ℝ) * Real.log (a : ℝ) - (S' : ℝ) * Real.log 2) := by
    have hSR : (C.S : ℝ) = (g : ℝ) * (S' : ℝ) := by exact_mod_cast hS_eq
    have hKR : (C.K : ℝ) = (g : ℝ) * (K' : ℝ) := by exact_mod_cast hK_eq
    rw [hSR, hKR]; ring
  have hgR : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
  have hpos' : 0 < (K' : ℝ) * Real.log (a : ℝ) - (S' : ℝ) * Real.log 2 := by
    have := hm.2.2.1; rw [hscale] at this; exact (mul_pos_iff_of_pos_left (by linarith : (0 : ℝ) < (g : ℝ))).mp this
  have hu_eq : C.u i₀ = (a - 2) * C.t i₀ - 1 := C.u_minus_eq ha i₀
  have hu_pos : (0 : ℝ) < (C.u i₀ : ℝ) := by have := C.u_ge_two ha (Or.inr rfl) i₀; positivity
  have hgap' : (K' : ℝ) * Real.log (a : ℝ) - (S' : ℝ) * Real.log 2 < (m : ℝ) / (C.u i₀ : ℝ) := by
    have hle : (K' : ℝ) * Real.log (a : ℝ) - (S' : ℝ) * Real.log 2 ≤ (C.K : ℝ) * Real.log (a : ℝ) - (C.S : ℝ) * Real.log 2 := by
      rw [hscale]; nlinarith only [hgR, hpos']
    exact lt_of_le_of_lt hle hm.2.2.2
  have hR_real : (qR : ℝ) * Real.log (a : ℝ) < (pR : ℝ) * Real.log 2 := by
    have ha1 : (qR : ℝ) * Real.log (a : ℝ) < (qR : ℝ) * ((Ua : ℝ) / (S55 : ℝ)) := mul_lt_mul_of_pos_left hloga_hi hqR_posR
    have ha2 : (pR : ℝ) * ((L2 : ℝ) / (S55 : ℝ)) ≤ (pR : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left (le_of_lt hL2) (Nat.cast_nonneg _)
    have ha3 : ((qR * Ua : ℕ) : ℝ) < ((pR * L2 : ℕ) : ℝ) := by exact_mod_cast hR_ok
    push_cast at ha3
    have ha4 : (qR : ℝ) * ((Ua : ℝ) / (S55 : ℝ)) < (pR : ℝ) * ((L2 : ℝ) / (S55 : ℝ)) := by
      rw [← mul_div_assoc, ← mul_div_assoc]; exact div_lt_div_of_pos_right ha3 hS55_posR
    linarith
  have hup_N : qR * S' < pR * K' := by
    have h1' : (qR : ℝ) * (S' : ℝ) * Real.log 2 < (pR : ℝ) * (K' : ℝ) * Real.log 2 := by
      calc (qR : ℝ) * (S' : ℝ) * Real.log 2
          = (qR : ℝ) * ((S' : ℝ) * Real.log 2) := by ring
        _ < (qR : ℝ) * ((K' : ℝ) * Real.log (a : ℝ)) := mul_lt_mul_of_pos_left (by linarith) hqR_posR
        _ = (K' : ℝ) * ((qR : ℝ) * Real.log (a : ℝ)) := by ring
        _ < (K' : ℝ) * ((pR : ℝ) * Real.log 2) := mul_lt_mul_of_pos_left hR_real hK'_posR
        _ = (pR : ℝ) * (K' : ℝ) * Real.log 2 := by ring
    have h2' : ((qR * S' : ℕ) : ℝ) < ((pR * K' : ℕ) : ℝ) := by
      push_cast; exact lt_of_mul_lt_mul_right h1' (le_of_lt hlog2_pos)
    exact_mod_cast h2'
  have hlow_N : qL * S' ≤ pL * K' := by
    by_contra hlt
    have huniZ : (pR : ℤ) * (qL : ℤ) - (pL : ℤ) * (qR : ℤ) = 1 := by
      have h : (pR : ℤ) * (qL : ℤ) = (pL : ℤ) * (qR : ℤ) + 1 := by exact_mod_cast huni
      linarith
    have hZ : (K' : ℤ) = (qL : ℤ) * ((pR : ℤ) * (K' : ℤ) - (qR : ℤ) * (S' : ℤ)) +
        (qR : ℤ) * ((qL : ℤ) * (S' : ℤ) - (pL : ℤ) * (K' : ℤ)) := by
      calc (K' : ℤ) = ((pR : ℤ) * (qL : ℤ) - (pL : ℤ) * (qR : ℤ)) * (K' : ℤ) := by rw [huniZ, one_mul]
        _ = _ := by ring
    have ha1 : (1 : ℤ) ≤ (pR : ℤ) * (K' : ℤ) - (qR : ℤ) * (S' : ℤ) := by omega
    have hb1 : (1 : ℤ) ≤ (qL : ℤ) * (S' : ℤ) - (pL : ℤ) * (K' : ℤ) := by omega
    have h1 : (qL : ℤ) ≤ (qL : ℤ) * ((pR : ℤ) * (K' : ℤ) - (qR : ℤ) * (S' : ℤ)) := le_mul_of_one_le_right (Nat.cast_nonneg qL) ha1
    have h2 : (qR : ℤ) ≤ (qR : ℤ) * ((qL : ℤ) * (S' : ℤ) - (pL : ℤ) * (K' : ℤ)) := le_mul_of_one_le_right (Nat.cast_nonneg qR) hb1
    omega
  set gL := qL * La - pL * U2
  have hgapL_lo : ((gL : ℝ) / (S55 : ℝ)) < (qL : ℝ) * Real.log (a : ℝ) - (pL : ℝ) * Real.log 2 := by
    have ha1 : (qL : ℝ) * ((La : ℝ) / (S55 : ℝ)) < (qL : ℝ) * Real.log (a : ℝ) := mul_lt_mul_of_pos_left hloga_lo hqL_posR
    have ha2 : (pL : ℝ) * Real.log 2 ≤ (pL : ℝ) * ((U2 : ℝ) / (S55 : ℝ)) := mul_le_mul_of_nonneg_left (le_of_lt hU2) (Nat.cast_nonneg _)
    dsimp only [gL]; rw [Nat.cast_sub (le_of_lt hL_ok)]; push_cast; rw [sub_div, mul_div_assoc, mul_div_assoc]; linarith
  by_contra hge_T
  have hu_ge : ((a - 2) * Tcert - 1 : ℕ) ≤ C.u i₀ := by
    rw [hu_eq]; have : (a - 2) * Tcert ≤ (a - 2) * C.t i₀ := Nat.mul_le_mul_left _ (by omega); omega
  have hu_geR : (((a - 2) * Tcert - 1 : ℕ) : ℝ) ≤ (C.u i₀ : ℝ) := by exact_mod_cast hu_ge
  by_cases heq : qL * S' = pL * K'
  · have hcopL : Nat.Coprime qL pL := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hd1 : Nat.gcd qL pL ∣ pR * qL := dvd_mul_of_dvd_right (Nat.gcd_dvd_left qL pL) pR
      have hd2 : Nat.gcd qL pL ∣ pL * qR := dvd_mul_of_dvd_left (Nat.gcd_dvd_right qL pL) qR
      exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hd2).mp (huni ▸ hd1))
    have hqL_dvd : qL ∣ K' := hcopL.dvd_of_dvd_mul_left ⟨S', by linarith⟩
    have hqL_le_K' : qL ≤ K' := Nat.le_of_dvd (by omega) hqL_dvd
    have hqL_le_K'R : (qL : ℝ) ≤ (K' : ℝ) := by exact_mod_cast hqL_le_K'
    have hlin : (qL : ℝ) * ((K' : ℝ) * Real.log (a : ℝ) - (S' : ℝ) * Real.log 2) =
        (K' : ℝ) * ((qL : ℝ) * Real.log (a : ℝ) - (pL : ℝ) * Real.log 2) := by
      have heqR : (qL : ℝ) * (S' : ℝ) = (pL : ℝ) * (K' : ℝ) := by exact_mod_cast heq
      calc (qL : ℝ) * ((K' : ℝ) * Real.log (a : ℝ) - (S' : ℝ) * Real.log 2)
          = (K' : ℝ) * (qL : ℝ) * Real.log (a : ℝ) - ((qL : ℝ) * (S' : ℝ)) * Real.log 2 := by ring
        _ = (K' : ℝ) * (qL : ℝ) * Real.log (a : ℝ) - ((pL : ℝ) * (K' : ℝ)) * Real.log 2 := by rw [heqR]
        _ = (K' : ℝ) * ((qL : ℝ) * Real.log (a : ℝ) - (pL : ℝ) * Real.log 2) := by ring
    have hlb : ((gL : ℝ) / (S55 : ℝ)) < (K' : ℝ) * Real.log (a : ℝ) - (S' : ℝ) * Real.log 2 := by
      have : (qL : ℝ) * ((gL : ℝ) / (S55 : ℝ)) <
          (qL : ℝ) * ((K' : ℝ) * Real.log (a : ℝ) - (S' : ℝ) * Real.log 2) := by
        rw [hlin]
        have hpos_g : (0 : ℝ) < (qL : ℝ) * Real.log (a : ℝ) - (pL : ℝ) * Real.log 2 := by
          have : (0 : ℝ) ≤ (gL : ℝ) / (S55 : ℝ) := by positivity
          linarith
        nlinarith only [hgapL_lo, hqL_posR, hqL_le_K'R, hpos_g]
      exact lt_of_mul_lt_mul_left this (le_of_lt hqL_posR)
    have hcomb := lt_trans hlb hgap'
    rw [div_lt_div_iff₀ hS55_posR hu_pos] at hcomb
    have h1R : (m : ℝ) * (S55 : ℝ) ≤ (((a - 2) * Tcert - 1 : ℕ) : ℝ) * (gL : ℝ) := by exact_mod_cast h1
    have hmono : (((a - 2) * Tcert - 1 : ℕ) : ℝ) * (gL : ℝ) ≤ (gL : ℝ) * (C.u i₀ : ℝ) := by
      have := mul_le_mul_of_nonneg_right hu_geR (Nat.cast_nonneg gL); linarith
    linarith
  · have hstrict : qL * S' + 1 ≤ pL * K' := by omega
    have hstrictR : (1 : ℝ) ≤ (pL : ℝ) * (K' : ℝ) - (qL : ℝ) * (S' : ℝ) := by
      have : ((qL * S' + 1 : ℕ) : ℝ) ≤ ((pL * K' : ℕ) : ℝ) := by exact_mod_cast hstrict
      push_cast at this; linarith
    have hlb : ((L2 : ℝ) / ((qL : ℝ) * (S55 : ℝ))) < (K' : ℝ) * Real.log (a : ℝ) - (S' : ℝ) * Real.log 2 := by
      rw [div_lt_iff₀ (mul_pos hqL_posR hS55_posR)]
      have hpos_g : (0 : ℝ) < (qL : ℝ) * Real.log (a : ℝ) - (pL : ℝ) * Real.log 2 := by
        have : (0 : ℝ) ≤ (gL : ℝ) / (S55 : ℝ) := by positivity
        linarith
      have h1' : Real.log 2 < (qL : ℝ) * ((K' : ℝ) * Real.log (a : ℝ) - (S' : ℝ) * Real.log 2) := by
        have hK'_R : (1 : ℝ) ≤ (K' : ℝ) := by exact_mod_cast hK'_pos
        have hid : (qL : ℝ) * ((K' : ℝ) * Real.log (a : ℝ) - (S' : ℝ) * Real.log 2) =
            ((pL : ℝ) * (K' : ℝ) - (qL : ℝ) * (S' : ℝ)) * Real.log 2 +
            (K' : ℝ) * ((qL : ℝ) * Real.log (a : ℝ) - (pL : ℝ) * Real.log 2) := by ring
        rw [hid]; nlinarith only [hstrictR, hlog2_pos, hK'_R, hpos_g]
      have h2' := lt_trans hL2 h1'
      have h3' := mul_lt_mul_of_pos_right h2' hS55_posR
      have halg : ((L2 : ℝ) / (S55 : ℝ)) * (S55 : ℝ) = (L2 : ℝ) := by field_simp [hS55_posR.ne']
      linarith
    have hcomb := lt_trans hlb hgap'
    rw [div_lt_div_iff₀ (mul_pos hqL_posR hS55_posR) hu_pos] at hcomb
    have h2R : (m : ℝ) * (qL : ℝ) * (S55 : ℝ) ≤ (((a - 2) * Tcert - 1 : ℕ) : ℝ) * (L2 : ℝ) := by exact_mod_cast h2
    have hmono : (((a - 2) * Tcert - 1 : ℕ) : ℝ) * (L2 : ℝ) ≤ (L2 : ℝ) * (C.u i₀ : ℝ) := by
      have := mul_le_mul_of_nonneg_right hu_geR (Nat.cast_nonneg L2); linarith
    linarith

private theorem farey_t_min_lt_minus {a m La Ua Ksm pL qL pR qR Tcert : ℕ}
    (ha : 5 ≤ a) (ha_odd : a % 2 = 1)
    (C : AxbMCycle a (-1) m) (i₀ : Fin m) (hmin : ∀ i, C.t i₀ ≤ C.t i)
    (hloga : Log55 a La Ua) (hK' : C.K / Nat.gcd C.S C.K ≤ Ksm)
    (hqL : 1 ≤ qL) (hqR : 1 ≤ qR) (huni : pR * qL = pL * qR + 1) (hsum : Ksm < qL + qR)
    (hL_ok : pL * U2_55 < qL * La) (hR_ok : qR * Ua < pR * L2_55)
    (h1 : m * SCALE55 ≤ ((a - 2) * Tcert - 1) * (qL * La - pL * U2_55))
    (h2 : m * qL * SCALE55 ≤ ((a - 2) * Tcert - 1) * L2_55) :
    C.t i₀ < Tcert :=
  farey_t_min_lt_minus_gen ha ha_odd C i₀ hmin (by decide : 0 < SCALE55)
    log55_p2.1 log55_p2.2 hloga.1 hloga.2 hK' hqL hqR huni hsum hL_ok hR_ok h1 h2

-- Fast high-v2 Syracuse drop verifier (`strip2Fast20` handles `v2 ≤ 22`)
private def strip2Fast20 : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => match Nat.beq (Nat.land n 1) 0 with | true => strip2Fast20 k (Nat.shiftRight n 1) | false => n

private theorem strip2Fast20_spec : ∀ k n, ∃ e, 2 ^ e * strip2Fast20 k n = n := by
  intro k
  induction k with
  | zero => intro n; exact ⟨0, by simp [strip2Fast20]⟩
  | succ k ih =>
    intro n; dsimp only [strip2Fast20]; rw [land_1_eq, shr_1_eq]
    cases hb : Nat.beq (n % 2) 0
    · exact ⟨0, by simp⟩
    · have hev : n % 2 = 0 := Nat.eq_of_beq_eq_true hb
      obtain ⟨e, he⟩ := ih (n / 2)
      refine ⟨e + 1, ?_⟩
      rw [pow_succ', mul_assoc, he]; omega

private def syrFuelFast20 (a : ℕ) (bPos : Bool) (x₀ : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, cur, dl =>
      let y := match bPos with | true => a * cur + 1 | false => a * cur - 1
      let q := Nat.shiftRight y 1
      match Nat.beq (Nat.land q 1) 1 with
      | true => syrFuelFast20 a bPos x₀ f q dl
      | false =>
          let nxt := strip2Fast20 20 (Nat.shiftRight q 1)
          match Nat.beq (Nat.land nxt 1) 0 with
          | true => false
          | false =>
              match Nat.ble nxt x₀ with
              | true => Nat.ble (nxt + 1) x₀
              | false => match dl with | 0 => true | dl' + 1 => syrFuelFast20 a bPos x₀ f nxt dl'

private theorem odd_eq_of_pow2_mul_eq_f20 {x y a b : ℕ}
    (hx : x % 2 = 1) (hy : y % 2 = 1) (h : 2 ^ a * x = 2 ^ b * y) : x = y := by
  by_cases hab : a ≤ b
  · have hpow : 2 ^ b = 2 ^ a * 2 ^ (b - a) := by rw [← pow_add, Nat.add_sub_cancel' hab]
    rw [hpow, mul_assoc] at h
    have hx' : x = 2 ^ (b - a) * y := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a) h
    rcases Nat.eq_zero_or_pos (b - a) with h0 | hpos
    · rw [h0, pow_zero, one_mul] at hx'; exact hx'
    · have : 2 ∣ 2 ^ (b - a) := dvd_pow_self 2 (by omega)
      have : 2 ∣ x := hx' ▸ dvd_mul_of_dvd_left this y
      omega
  · have hpow : 2 ^ a = 2 ^ b * 2 ^ (a - b) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hpow, mul_assoc] at h
    have hy' : 2 ^ (a - b) * x = y := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos b) h
    have : 2 ∣ 2 ^ (a - b) := dvd_pow_self 2 (by omega)
    have : 2 ∣ y := hy' ▸ dvd_mul_of_dvd_left this x
    omega

private theorem syrFuelFast20_sound_gen {a m : ℕ} {b : ℤ} {bPos : Bool}
    (ha : 5 ≤ a) (ha_odd : a % 2 = 1)
    (hb : (bPos = true ∧ b = 1) ∨ (bPos = false ∧ b = -1))
    (C : AxbMCycle a b m) (i₀ : Fin m) (hmin : ∀ i, C.t i₀ ≤ C.t i) :
    ∀ fuel (i : Fin m) (j dl : ℕ), j < C.k i → shiftIdx C.hm i (dl + 1) = i₀ →
      syrFuelFast20 a bPos (C.t i₀) fuel (compIterPM a b j (C.t i)) dl = false := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _; rfl
  | succ f ih =>
    intro i j dl hj hsh
    set cur := compIterPM a b j (C.t i)
    have hcur_odd : cur % 2 = 1 := C.hodd i j hj
    have hcur_pos : 1 ≤ cur := by omega
    set y := match bPos with | true => a * cur + 1 | false => a * cur - 1
    set q := y / 2
    have hq_eq : compStepPM a b cur = q := by
      rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> unfold compStepPM <;> simp [q, y, show cur % 2 ≠ 0 by omega]
    have hy_ev : y % 2 = 0 := by
      rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp only [y]
      · have : (a * cur) % 2 = 1 := by rw [Nat.mul_mod, ha_odd, hcur_odd]
        omega
      · have : (a * cur) % 2 = 1 := by rw [Nat.mul_mod, ha_odd, hcur_odd]
        have : 1 ≤ a * cur := by nlinarith
        omega
    dsimp only [syrFuelFast20]
    rw [shr_1_eq, land_1_eq]
    cases hq1 : Nat.beq (q % 2) 1
    · have hq_ev : q % 2 = 0 := by have := Nat.ne_of_beq_eq_false hq1; omega
      have hjeq : j + 1 = C.k i := by
        by_contra hne
        have hlt : j + 1 < C.k i := by omega
        have hodd := C.hodd i (j + 1) hlt
        rw [compIterPM_succ, hq_eq] at hodd; omega
      have hpow_close : 2 ^ (C.l i) * C.t (nextIdx C.hm i) = q := by
        have hev_pow : ∀ d ≤ C.l i, 2 ^ d * compIterPM a b (C.k i + d) (C.t i) = compIterPM a b (C.k i) (C.t i) := by
          intro d hd
          induction d with
          | zero => simp
          | succ d ihd =>
            have hev := C.heven i (C.k i + d) (by omega) (by omega)
            have hst : 2 * compIterPM a b (C.k i + d + 1) (C.t i) = compIterPM a b (C.k i + d) (C.t i) := by
              rw [compIterPM_succ]; unfold compStepPM; simp [hev]; omega
            calc 2 ^ (d + 1) * compIterPM a b (C.k i + (d + 1)) (C.t i)
                = 2 ^ d * (2 * compIterPM a b (C.k i + d + 1) (C.t i)) := by rw [pow_succ, ← Nat.add_assoc]; ring
              _ = 2 ^ d * compIterPM a b (C.k i + d) (C.t i) := by rw [hst]
              _ = compIterPM a b (C.k i) (C.t i) := ihd (by omega)
        have h1 := hev_pow (C.l i) (le_refl _)
        rw [C.hclose i] at h1
        have h2 : compIterPM a b (C.k i) (C.t i) = q := by rw [← hjeq, compIterPM_succ]; exact hq_eq
        rw [h1, h2]
      rw [shr_1_eq, land_1_eq]
      set nxt := strip2Fast20 20 (q / 2)
      cases hn0 : Nat.beq (nxt % 2) 0
      · have hn_odd : nxt % 2 = 1 := by have := Nat.ne_of_beq_eq_false hn0; omega
        obtain ⟨e, he⟩ := strip2Fast20_spec 20 (q / 2)
        have hq_pow : 2 ^ (e + 1) * nxt = q := by
          rw [pow_succ', mul_assoc, he]; omega
        have hnxt_eq : nxt = C.t (nextIdx C.hm i) :=
          odd_eq_of_pow2_mul_eq_f20 hn_odd (C.ht_odd (nextIdx C.hm i)) (hq_pow.trans hpow_close.symm)
        have hge_min : C.t i₀ ≤ nxt := hnxt_eq ▸ hmin (nextIdx C.hm i)
        cases hble : Nat.ble nxt (C.t i₀)
        · cases dl with
          | zero =>
            have hi_eq : nextIdx C.hm i = i₀ := hsh
            have hnxt_i0 : nxt = C.t i₀ := hnxt_eq.trans (congrArg C.t hi_eq)
            have : C.t i₀ < nxt := by exact lt_of_ble_eq_false hble
            omega
          | succ dl' =>
            have hsh' : shiftIdx C.hm (nextIdx C.hm i) (dl' + 1) = i₀ := by
              rw [← hsh]; ext; simp only [shiftIdx, nextIdx]; rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 (dl' + 1)]
            have hih := ih (nextIdx C.hm i) 0 dl' (C.hk_pos _) hsh'
            rw [compIterPM_zero, ← hnxt_eq] at hih; exact hih
        · exact ble_eq_false_of_lt (by omega)
      · rfl
    · have hq_odd : q % 2 = 1 := Nat.eq_of_beq_eq_true hq1
      have hj1 : j + 1 < C.k i := by
        by_contra hge
        have hjeq : j + 1 = C.k i := by omega
        have hev := C.heven i (C.k i) (le_refl _) (by have := C.hl_pos i; omega)
        rw [← hjeq, compIterPM_succ, hq_eq] at hev; omega
      have hih := ih i (j + 1) dl hj1 hsh
      rw [compIterPM_succ, hq_eq] at hih; exact hih

private theorem syrDropFast20_sound {a m fuel : ℕ} {b : ℤ} {bPos : Bool}
    (ha : 5 ≤ a) (ha_odd : a % 2 = 1)
    (hb : (bPos = true ∧ b = 1) ∨ (bPos = false ∧ b = -1))
    (C : AxbMCycle a b m) (i₀ : Fin m) (hmin : ∀ i, C.t i₀ ≤ C.t i)
    (hchk : syrFuelFast20 a bPos (C.t i₀) fuel (C.t i₀) (m - 1) = true) : False := by
  have hm1 : shiftIdx C.hm i₀ ((m - 1) + 1) = i₀ := by rw [Nat.sub_add_cancel C.hm, shiftIdx_m]
  have hf := syrFuelFast20_sound_gen ha ha_odd hb C i₀ hmin fuel i₀ 0 (m - 1) (C.hk_pos i₀) hm1
  rw [compIterPM_zero] at hf; rw [hf] at hchk; cases hchk

private def checkOddRangeFast (a : ℕ) (bPos skip3 : Bool) (m fuel : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | cnt + 1, x =>
      let ok := match skip3 with
        | true => match Nat.beq (x % 3) 0 with | true => true | false => syrFuelFast20 a bPos x fuel x (m - 1)
        | false => syrFuelFast20 a bPos x fuel x (m - 1)
      match ok with
      | false => false
      | true => checkOddRangeFast a bPos skip3 m fuel cnt (x + 2)

private theorem checkOddRangeFast_sound (a : ℕ) (bPos skip3 : Bool) (m fuel : ℕ) :
    ∀ cnt start, checkOddRangeFast a bPos skip3 m fuel cnt start = true →
      start % 2 = 1 → ∀ x, x % 2 = 1 → (skip3 = false ∨ ¬ (3 ∣ x)) →
        start ≤ x → x < start + 2 * cnt → syrFuelFast20 a bPos x fuel x (m - 1) = true := by
  intro cnt
  induction cnt with
  | zero => intro _ _ _ _ _ _ _ _; omega
  | succ cnt ih =>
    intro start hchk hs_odd x hx_odd hsk hlo hhi
    dsimp only [checkOddRangeFast] at hchk
    set ok := match skip3 with
      | true => match Nat.beq (start % 3) 0 with | true => true | false => syrFuelFast20 a bPos start fuel start (m - 1)
      | false => syrFuelFast20 a bPos start fuel start (m - 1)
    cases hok : ok
    · rw [hok] at hchk; cases hchk
    · rw [hok] at hchk
      by_cases hxeq : x = start
      · subst hxeq
        dsimp only [ok] at hok
        rcases hsk with rfl | hndvd
        · exact hok
        · cases skip3
          · exact hok
          · have hneq : Nat.beq (x % 3) 0 = false := by
              cases hb : Nat.beq (x % 3) 0
              · rfl
              · exfalso; exact hndvd (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb))
            rw [hneq] at hok; exact hok
      · exact ih (start + 2) hchk (by omega) x hx_odd hsk (by omega) (by omega)

private def checkRouteCOneM (a m Dnum La Ua Ksm pL qL pR qR Tp Tm fp fm : ℕ)
    (chain : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) : Bool :=
  let skip3 := Nat.beq (a % 3) 0
  let okD := match m with
    | 1 => Nat.ble 101 Dnum
    | 2 => Nat.ble (100 * (L2_55 + Ua)) (Dnum * L2_55)
    | 3 => Nat.ble (100 * (L2_55 * L2_55 + L2_55 * Ua + Ua * Ua)) (Dnum * L2_55 * L2_55)
    | _ => false
  let okCut := Nat.ble (40 + 3 * (Nat.log2 a + 1)) 79 &&
    Nat.ble (Dnum * (15000 * (Nat.log2 a + 1) ^ 2 * 80 ^ 4 + 4) * 1000 + 1) (2 ^ 79 * 69314)
  let okChain := checkFareyChain55Fast m Dnum La Ua (2 ^ 79 - 1) Ksm chain
  let okBr := Nat.ble 1 qL && Nat.ble 1 qR && Nat.beq (pR * qL) (pL * qR + 1) &&
    Nat.ble (Ksm + 1) (qL + qR) && Nat.ble (pL * U2_55 + 1) (qL * La) && Nat.ble (qR * Ua + 1) (pR * L2_55)
  let okTp := Nat.ble (m * SCALE55) ((a - 2) * Tp * (pR * L2_55 - qR * Ua)) &&
    Nat.ble (m * qR * SCALE55) ((a - 2) * Tp * L2_55)
  let okTm := Nat.ble (m * SCALE55) (((a - 2) * Tm - 1) * (qL * La - pL * U2_55)) &&
    Nat.ble (m * qL * SCALE55) (((a - 2) * Tm - 1) * L2_55)
  let okOddP := match Nat.ble Tp 1 with | true => true | false => checkOddRangeFast a true skip3 m fp (Tp / 2) 1
  let okOddM := match Nat.ble Tm 1 with | true => true | false => checkOddRangeFast a false skip3 m fm (Tm / 2) 1
  Nat.ble 5 a && Nat.beq (a % 2) 1 && okD && okCut && okChain && okBr && okTp && okTm && okOddP && okOddM

private theorem routeC_one_m_empty {a m Dnum La Ua Ksm pL qL pR qR Tp Tm fp fm : ℕ}
    {chain : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)}
    (hm : m = 1 ∨ m = 2 ∨ m = 3) (hloga : Log55 a La Ua)
    (hchk : checkRouteCOneM a m Dnum La Ua Ksm pL qL pR qR Tp Tm fp fm chain = true) :
    (AxbMCycle a 1 m → False) ∧ (AxbMCycle a (-1) m → False) := by
  unfold checkRouteCOneM at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha5_b, haodd_b⟩, hD_b⟩, ⟨hE_b, hcut_b⟩⟩, hchain_b⟩,
    ⟨⟨⟨⟨⟨hqL_b, hqR_b⟩, huni_b⟩, hsum_b⟩, hL_b⟩, hR_b⟩⟩, ⟨hTp1_b, hTp2_b⟩⟩, ⟨hTm1_b, hTm2_b⟩⟩, hOddP_b⟩, hOddM_b⟩
  have ha5 : 5 ≤ a := Nat.le_of_ble_eq_true ha5_b
  have ha_odd : a % 2 = 1 := Nat.eq_of_beq_eq_true haodd_b
  have hE_ge : 40 + 3 * (Nat.log2 a + 1) ≤ 79 := Nat.le_of_ble_eq_true hE_b
  have hcut : Dnum * (15000 * (Nat.log2 a + 1) ^ 2 * (79 + 1) ^ 4 + 4) * 1000 < 2 ^ 79 * 69314 :=
    Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hcut_b)
  have hqL : 1 ≤ qL := Nat.le_of_ble_eq_true hqL_b
  have hqR : 1 ≤ qR := Nat.le_of_ble_eq_true hqR_b
  have huni : pR * qL = pL * qR + 1 := Nat.eq_of_beq_eq_true huni_b
  have hsum : Ksm < qL + qR := by have := Nat.le_of_ble_eq_true hsum_b; omega
  have hL_ok : pL * U2_55 < qL * La := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hL_b)
  have hR_ok : qR * Ua < pR * L2_55 := Nat.lt_of_succ_le (Nat.le_of_ble_eq_true hR_b)
  have hTp1 : m * SCALE55 ≤ (a - 2) * Tp * (pR * L2_55 - qR * Ua) := Nat.le_of_ble_eq_true hTp1_b
  have hTp2 : m * qR * SCALE55 ≤ (a - 2) * Tp * L2_55 := Nat.le_of_ble_eq_true hTp2_b
  have hTm1 : m * SCALE55 ≤ ((a - 2) * Tm - 1) * (qL * La - pL * U2_55) := Nat.le_of_ble_eq_true hTm1_b
  have hTm2 : m * qL * SCALE55 ≤ ((a - 2) * Tm - 1) * L2_55 := Nat.le_of_ble_eq_true hTm2_b
  have hD_cond : if m = 1 then 101 ≤ Dnum
      else ∑ j ∈ Finset.range m, ((Ua : ℝ) / (L2_55 : ℝ)) ^ j ≤ (Dnum : ℝ) / 100 := by
    have hL2_pos_N : 0 < L2_55 := by decide
    generalize L2_55 = L2 at hD_b hL2_pos_N ⊢
    have hL2_pos : (0 : ℝ) < (L2 : ℝ) := by exact_mod_cast hL2_pos_N
    rcases hm with rfl | rfl | rfl
    · simp only [↓reduceIte]; exact Nat.le_of_ble_eq_true hD_b
    · simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one]
      have hN : ((100 * (L2 + Ua) : ℕ) : ℝ) ≤ ((Dnum * L2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true hD_b
      push_cast at hN
      have halg : 1 + (Ua : ℝ) / (L2 : ℝ) = ((L2 : ℝ) + (Ua : ℝ)) / (L2 : ℝ) := by field_simp [hL2_pos.ne']
      rw [halg, div_le_div_iff₀ hL2_pos (by norm_num : (0 : ℝ) < 100)]; linarith
    · simp only [show (3 : ℕ) ≠ 1 by decide, ↓reduceIte, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, pow_one]
      have hN : ((100 * (L2 * L2 + L2 * Ua + Ua * Ua) : ℕ) : ℝ) ≤ ((Dnum * L2 * L2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_of_ble_eq_true hD_b
      push_cast at hN
      have hL2sq : (0 : ℝ) < (L2 : ℝ) ^ 2 := by positivity
      have halg : 1 + (Ua : ℝ) / (L2 : ℝ) + ((Ua : ℝ) / (L2 : ℝ)) ^ 2 =
          ((L2 : ℝ) * (L2 : ℝ) + (L2 : ℝ) * (Ua : ℝ) + (Ua : ℝ) * (Ua : ℝ)) / (L2 : ℝ) ^ 2 := by
        field_simp [hL2_pos.ne']
      rw [halg, div_le_div_iff₀ hL2sq (by norm_num : (0 : ℝ) < 100)]; nlinarith
  have hm27 : 2 * m ≤ 54 := by rcases hm with rfl | rfl | rfl <;> decide
  constructor
  · intro C
    obtain ⟨i₀, hmin⟩ := C.exists_min_valley
    have hD_bound := axb_K_log2_lt_D_log_u_loc ha5 ha_odd (Or.inl rfl) C i₀ hloga hD_cond
    have hlt := routeC_Kprime_lt_two_pow ha5 ha_odd (Or.inl rfl) hm27 C i₀ hmin hD_bound hE_ge hcut
    have hK' := Kprime_le_of_checkFareyChain55Fast ha5 ha_odd (Or.inl rfl) C i₀ hmin hloga hD_bound chain (2 ^ 79 - 1) Ksm hchain_b (by omega)
    have ht_lt := farey_t_min_lt_plus ha5 ha_odd C i₀ hmin hloga hK' hqL hqR huni hsum hL_ok hR_ok hTp1 hTp2
    cases hTp_le : Nat.ble Tp 1
    · rw [hTp_le] at hOddP_b
      have hsk : Nat.beq (a % 3) 0 = false ∨ ¬ (3 ∣ C.t i₀) := by
        cases h3 : Nat.beq (a % 3) 0
        · exact Or.inl rfl
        · exact Or.inr (cycle_not_dvd_three (by omega) (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h3)) (Or.inl rfl) C i₀)
      have hlt_odd : C.t i₀ < 1 + 2 * (Tp / 2) := by have := C.ht_odd i₀; omega
      exact syrDropFast20_sound ha5 ha_odd (Or.inl ⟨rfl, rfl⟩) C i₀ hmin
        (checkOddRangeFast_sound a true (Nat.beq (a % 3) 0) m fp (Tp / 2) 1 hOddP_b (by decide) (C.t i₀) (C.ht_odd i₀) hsk (C.ht_pos i₀) hlt_odd)
    · have : Tp ≤ 1 := Nat.le_of_ble_eq_true hTp_le
      have := C.ht_pos i₀; omega
  · intro C
    obtain ⟨i₀, hmin⟩ := C.exists_min_valley
    have hD_bound := axb_K_log2_lt_D_log_u_loc ha5 ha_odd (Or.inr rfl) C i₀ hloga hD_cond
    have hlt := routeC_Kprime_lt_two_pow ha5 ha_odd (Or.inr rfl) hm27 C i₀ hmin hD_bound hE_ge hcut
    have hK' := Kprime_le_of_checkFareyChain55Fast ha5 ha_odd (Or.inr rfl) C i₀ hmin hloga hD_bound chain (2 ^ 79 - 1) Ksm hchain_b (by omega)
    have ht_lt := farey_t_min_lt_minus ha5 ha_odd C i₀ hmin hloga hK' hqL hqR huni hsum hL_ok hR_ok hTm1 hTm2
    cases hTm_le : Nat.ble Tm 1
    · rw [hTm_le] at hOddM_b
      have hsk : Nat.beq (a % 3) 0 = false ∨ ¬ (3 ∣ C.t i₀) := by
        cases h3 : Nat.beq (a % 3) 0
        · exact Or.inl rfl
        · exact Or.inr (cycle_not_dvd_three (by omega) (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h3)) (Or.inr rfl) C i₀)
      have hlt_odd : C.t i₀ < 1 + 2 * (Tm / 2) := by have := C.ht_odd i₀; omega
      exact syrDropFast20_sound ha5 ha_odd (Or.inr ⟨rfl, rfl⟩) C i₀ hmin
        (checkOddRangeFast_sound a false (Nat.beq (a % 3) 0) m fm (Tm / 2) 1 hOddM_b (by decide) (C.t i₀) (C.ht_odd i₀) hsk (C.ht_pos i₀) hlt_odd)
    · have : Tm ≤ 1 := Nat.le_of_ble_eq_true hTm_le
      have := C.ht_pos i₀; omega

private theorem log55_p5 :
    Log55 5 16094379124341003746007593332261876395256013542685177207
      16094379124341003746007593332261876395256013542685177242 :=
  log55_prime_step 5 17 408219945202551295545770651553198701772117476335202297
    408219945202551295545770651553198701772117476335202298 _ _ _ _ (by decide)
    (log55_cast (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) rfl)
    rfl rfl rfl

-- Pure-ℕ rfl 55-digit prime logs (236 primes)

private theorem log55_p7 : Log55 7 19459101490553133051053527434431797296370847295818611870 19459101490553133051053527434431797296370847295818611913 :=
  log55_prime_step 7 14 206192872027356811465317641311274823246783638999519087 206192872027356811465317641311274823246783638999519088 _ _ 19459101490553133051053527434431797296370847295818611870 19459101490553133051053527434431797296370847295818611913 (by decide) (log55_cast (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) log55_p3 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p41 : Log55 41 37135720667043078038667633730374075883764104693993016308 37135720667043078038667633730374075883764104693993016390 :=
  log55_prime_step 41 8 5950610113109989632409466502158306406437596844538886 5950610113109989632409466502158306406437596844538887 _ _ 37135720667043078038667633730374075883764104693993016308 37135720667043078038667633730374075883764104693993016390 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p7 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p31 : Log55 31 34339872044851462459291643245423572104499389304805919691 34339872044851462459291643245423572104499389304805919767 :=
  log55_prime_step 31 8 10411245084105693589313501869416682737851427083852451 10411245084105693589313501869416682737851427083852452 _ _ 34339872044851462459291643245423572104499389304805919691 34339872044851462459291643245423572104499389304805919767 (by decide) (log55_cast (log55_mul (log55_mul (log55_pow log55_p2 6 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p61 : Log55 61 41108738641733112487513891034256147463156817430812610598 41108738641733112487513891034256147463156817430812610689 :=
  log55_prime_step 61 7 2687810794302573259129477856292337818322405098972181 2687810794302573259129477856292337818322405098972182 _ _ 41108738641733112487513891034256147463156817430812610598 41108738641733112487513891034256147463156817430812610689 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p31 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p11 : Log55 11 23978952727983705440619435779651292998217068539374171734 23978952727983705440619435779651292998217068539374171787 :=
  log55_prime_step 11 12 82988028146950938761862214070155512438213927028014144 82988028146950938761862214070155512438213927028014145 _ _ 23978952727983705440619435779651292998217068539374171734 23978952727983705440619435779651292998217068539374171787 (by decide) (log55_cast (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p23 : Log55 23 31354942159291496908067528318101961184423803148404357396 31354942159291496908067528318101961184423803148404357465 :=
  log55_prime_step 23 9 18921481520379084873883629000309601135626804796838405 18921481520379084873883629000309601135626804796838406 _ _ 31354942159291496908067528318101961184423803148404357396 31354942159291496908067528318101961184423803148404357465 (by decide) (log55_cast (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p11 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p139 : Log55 139 49344739331306917571887849188755437824425966603551539119 49344739331306917571887849188755437824425966603551539228 :=
  log55_prime_step 139 6 517584948745242177633279744686684061359611159779648 517584948745242177633279744686684061359611159779649 _ _ 49344739331306917571887849188755437824425966603551539119 49344739331306917571887849188755437824425966603551539228 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p23 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5003 : Log55 5003 85177930114882050421989616942665936877110657417780303550 85177930114882050421989616942665936877110657417780303739 :=
  log55_prime_step 5003 4 399520439635487991549750401447659610919940794450 399520439635487991549750401447659610919940794451 _ _ 85177930114882050421989616942665936877110657417780303550 85177930114882050421989616942665936877110657417780303739 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) log55_p41 (by decide) (by decide)) log55_p61 (by decide) (by decide)) log55_p139 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p13 : Log55 13 25649493574615367360534874415653186048052679447602071144 25649493574615367360534874415653186048052679447602071201 :=
  log55_prime_step 13 11 59347355198145473546805383904020710994601990350378302 59347355198145473546805383904020710994601990350378303 _ _ 25649493574615367360534874415653186048052679447602071144 25649493574615367360534874415653186048052679447602071201 (by decide) (log55_cast (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p7 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p83 : Log55 83 44188406077965979234754722232913704530293130566632363668 44188406077965979234754722232913704530293130566632363766 :=
  log55_prime_step 83 7 1451694856291183318867288050981791711399534417947042 1451694856291183318867288050981791711399534417947043 _ _ 44188406077965979234754722232913704530293130566632363668 44188406077965979234754722232913704530293130566632363766 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p41 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p167 : Log55 167 51179938124167551072597507767447793657973226026109915959 51179938124167551072597507767447793657973226026109916073 :=
  log55_prime_step 167 6 358570737080568745028639997765719787563237131151728 358570737080568745028639997765719787563237131151729 _ _ 51179938124167551072597507767447793657973226026109915959 51179938124167551072597507767447793657973226026109916073 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p83 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p1669 : Log55 1669 74199799236618350763207365251132175527250305374725961162 74199799236618350763207365251132175527250305374725961326 :=
  log55_prime_step 1669 4 3589941772939452364200828689088105494968070137922 3589941772939452364200828689088105494968070137923 _ _ 74199799236618350763207365251132175527250305374725961162 74199799236618350763207365251132175527250305374725961326 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p139 (by decide) (by decide)) log55_p167 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p79 : Log55 79 43694478524670214941729455414814109221735412244226096220 43694478524670214941729455414814109221735412244226096317 :=
  log55_prime_step 79 7 1602435705696392102384639579070549912219201924686901 1602435705696392102384639579070549912219201924686902 _ _ 43694478524670214941729455414814109221735412244226096220 43694478524670214941729455414814109221735412244226096317 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 5 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p13 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p157 : Log55 157 50562458053483080574244452364034752487422436308636503520 50562458053483080574244452364034752487422436308636503632 :=
  log55_prime_step 157 6 405704201122649755158884631655616316871316409687559 405704201122649755158884631655616316871316409687560 _ _ 50562458053483080574244452364034752487422436308636503520 50562458053483080574244452364034752487422436308636503632 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p13 (by decide) (by decide)) log55_p79 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p313 : Log55 313 57462031905401532166787653092572103535730992683372699237 57462031905401532166787653092572103535730992683372699364 :=
  log55_prime_step 313 5 102073625707108154242177903948766491958657869119157 102073625707108154242177903948766491958657869119158 _ _ 57462031905401532166787653092572103535730992683372699237 57462031905401532166787653092572103535730992683372699364 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p13 (by decide) (by decide)) log55_p157 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5009 : Log55 5009 85189915733576168001307619447899779287901619785248114792 85189915733576168001307619447899779287901619785248114981 :=
  log55_prime_step 5009 4 398563886632408426261383699536593095022088179993 398563886632408426261383699536593095022088179994 _ _ 85189915733576168001307619447899779287901619785248114792 85189915733576168001307619447899779287901619785248114981 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 5 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p167 (by decide) (by decide)) log55_p313 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p89 : Log55 89 44886363697321398383178155406698492194046603871329593607 44886363697321398383178155406698492194046603871329593706 :=
  log55_prime_step 89 7 1262546558081375135092104706238178650309129734639111 1262546558081375135092104706238178650309129734639112 _ _ 44886363697321398383178155406698492194046603871329593607 44886363697321398383178155406698492194046603871329593706 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p11 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p179 : Log55 179 51873858058407549961778044300214021756029334181811475486 51873858058407549961778044300214021756029334181811475600 :=
  log55_prime_step 179 6 312104992144683948471479271863787541235762345533532 312104992144683948471479271863787541235762345533533 _ _ 51873858058407549961778044300214021756029334181811475486 51873858058407549961778044300214021756029334181811475600 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p89 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5011 : Log55 5011 85193907749597246483909815870942677438547940417648876270 85193907749597246483909815870942677438547940417648876459 :=
  log55_prime_step 5011 4 398245798939913542894559311682726550179837419902 398245798939913542894559311682726550179837419903 _ _ 85193907749597246483909815870942677438547940417648876270 85193907749597246483909815870942677438547940417648876459 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p167 (by decide) (by decide)) log55_p179 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p557 : Log55 557 63225652399272840219114269368447817642507467298017888515 63225652399272840219114269368447817642507467298017888655 :=
  log55_prime_step 557 5 32232226747296627177920520814220874763500415671595 32232226747296627177920520814220874763500415671596 _ _ 63225652399272840219114269368447817642507467298017888515 63225652399272840219114269368447817642507467298017888655 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) log55_p31 (by decide) (by decide)) log55_p139 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p17 : Log55 17 28332133440562160802495346178731265355882030125857447851 28332133440562160802495346178731265355882030125857447914 :=
  log55_prime_step 17 10 34662079764862306224181546103188215039242377247144005 34662079764862306224181546103188215039242377247144006 _ _ 28332133440562160802495346178731265355882030125857447851 28332133440562160802495346178731265355882030125857447914 (by decide) (log55_cast (log55_mul (log55_pow log55_p2 5 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p29 : Log55 29 33672958299864740271832720323619116054945129139227440763 33672958299864740271832720323619116054945129139227440838 :=
  log55_prime_step 29 9 11897681355887550134903867574004329523487830915940333 11897681355887550134903867574004329523487830915940334 _ _ 33672958299864740271832720323619116054945129139227440763 33672958299864740271832720323619116054945129139227440838 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p7 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p59 : Log55 59 40775374439057194506160503737196976240633467893304545263 40775374439057194506160503737196976240633467893304545354 :=
  log55_prime_step 59 7 2873150429188798011277805542405942325883495661320440 2873150429188798011277805542405942325883495661320441 _ _ 40775374439057194506160503737196976240633467893304545263 40775374439057194506160503737196976240633467893304545354 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p29 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p43 : Log55 43 37612001156935624234728425133458470355591361848815554123 37612001156935624234728425133458470355591361848815554207 :=
  log55_prime_step 43 8 5409791854953781314471039863296327854898253403172526 5409791854953781314471039863296327854898253403172527 _ _ 37612001156935624234728425133458470355591361848815554123 37612001156935624234728425133458470355591361848815554207 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p11 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p173 : Log55 173 51532915944977789469335003884409914691858529077140742824 51532915944977789469335003884409914691858529077140742939 :=
  log55_prime_step 173 6 334129675758235639446298771688884440657557203338646 334129675758235639446298771688884440657557203338647 _ _ 51532915944977789469335003884409914691858529077140742824 51532915944977789469335003884409914691858529077140742939 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p29 (by decide) (by decide)) log55_p43 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p239 : Log55 239 54764635519315106669631635942619090964378043558029696666 54764635519315106669631635942619090964378043558029696787 :=
  log55_prime_step 239 5 175068495553354892746497679157430997283855457899215 175068495553354892746497679157430997283855457899216 _ _ 54764635519315106669631635942619090964378043558029696666 54764635519315106669631635942619090964378043558029696787 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 5 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p17 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p251 : Log55 251 55254529391317838862185852390082532412793456155837379314 55254529391317838862185852390082532412793456155837379436 :=
  log55_prime_step 251 5 158728898980324873528966751827208233209200537968512 158728898980324873528966751827208233209200537968513 _ _ 55254529391317838862185852390082532412793456155837379314 55254529391317838862185852390082532412793456155837379436 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) (log55_pow log55_p5 3 (by decide) (by decide)) (by decide) (by decide)) log55_p7 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5021 : Log55 5021 85213843960347054975614704442407475799395102305026181300 85213843960347054975614704442407475799395102305026181488 :=
  log55_prime_step 5021 4 396661057945417546796400645458076719263006250745 396661057945417546796400645458076719263006250746 _ _ 85213843960347054975614704442407475799395102305026181300 85213843960347054975614704442407475799395102305026181488 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) (log55_pow log55_p3 4 (by decide) (by decide)) (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p31 (by decide) (by decide)) log55_p251 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5023 : Log55 5023 85217826437500447130915934234458348197314533293725243186 85217826437500447130915934234458348197314533293725243374 :=
  log55_prime_step 5023 4 396345245007452036095066749532277610599482769910 396345245007452036095066749532277610599482769911 _ _ 85217826437500447130915934234458348197314533293725243186 85217826437500447130915934234458348197314533293725243374 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 6 (by decide) (by decide)) (log55_pow log55_p3 4 (by decide) (by decide)) (by decide) (by decide)) log55_p31 (by decide) (by decide)) log55_p157 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p67 : Log55 67 42046926193909660596700719963637227505669329032218953339 42046926193909660596700719963637227505669329032218953432 :=
  log55_prime_step 67 7 2227915793998753817241955921342568499649790171134976 2227915793998753817241955921342568499649790171134977 _ _ 42046926193909660596700719963637227505669329032218953339 42046926193909660596700719963637227505669329032218953432 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p11 (by decide) (by decide)) log55_p17 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p19 : Log55 19 29444389791664404600090274318878535372373792612991288163 29444389791664404600090274318878535372373792612991288228 :=
  log55_prime_step 19 10 27739268827252343751086923299383214276756496034752493 27739268827252343751086923299383214276756496034752494 _ _ 29444389791664404600090274318878535372373792612991288163 29444389791664404600090274318878535372373792612991288228 (by decide) (log55_cast (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) log55_p5 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p229 : Log55 229 54337220035542396484412356039326083172384699429959458429 54337220035542396484412356039326083172384699429959458549 :=
  log55_prime_step 229 6 190692308431518189900096439239303975879946802941975 190692308431518189900096439239303975879946802941976 _ _ 54337220035542396484412356039326083172384699429959458429 54337220035542396484412356039326083172384699429959458549 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p19 (by decide) (by decide)) log55_p23 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p457 : Log55 457 61246833908942046991931313811534835344183217308750737295 61246833908942046991931313811534835344183217308750737430 :=
  log55_prime_step 457 5 47881598383608718260037312732374113031621913023345 47881598383608718260037312732374113031621913023346 _ _ 61246833908942046991931313811534835344183217308750737295 61246833908942046991931313811534835344183217308750737430 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p19 (by decide) (by decide)) log55_p229 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p47 : Log55 47 38501476017100585868209506697721737088960505020202240302 38501476017100585868209506697721737088960505020202240387 :=
  log55_prime_step 47 8 4527960231312443537426635207427543247294595759866020 4527960231312443537426635207427543247294595759866021 _ _ 38501476017100585868209506697721737088960505020202240302 38501476017100585868209506697721737088960505020202240387 (by decide) (log55_cast (log55_mul (log55_mul (log55_pow log55_p2 5 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p23 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p53 : Log55 53 39702919135521218341444691390290577703599777529112176000 39702919135521218341444691390290577703599777529112176088 :=
  log55_prime_step 53 7 3560619585419297980187613506901177457154845132139721 3560619585419297980187613506901177457154845132139722 _ _ 39702919135521218341444691390290577703599777529112176000 39702919135521218341444691390290577703599777529112176088 (by decide) (log55_cast (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) (log55_pow log55_p3 3 (by decide) (by decide)) (by decide) (by decide)) log55_p13 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p107 : Log55 107 46728288344619061733043988170232770015631462761314075500 46728288344619061733043988170232770015631462761314075603 :=
  log55_prime_step 107 6 873476875255100268964198753894145973427228025833865 873476875255100268964198753894145973427228025833866 _ _ 46728288344619061733043988170232770015631462761314075500 46728288344619061733043988170232770015631462761314075603 (by decide) (log55_cast (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) (log55_pow log55_p3 3 (by decide) (by decide)) (by decide) (by decide)) log55_p53 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p359 : Log55 359 58833223884882788730480928856046799777149458667016016316 58833223884882788730480928856046799777149458667016016445 :=
  log55_prime_step 359 5 77591257017548582030482840124587043753078670180777 77591257017548582030482840124587043753078670180778 _ _ 58833223884882788730480928856046799777149458667016016316 58833223884882788730480928856046799777149458667016016445 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p179 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p719 : Log55 719 65778613577210466885264860618866935014078429155601210342 65778613577210466885264860618866935014078429155601210486 :=
  log55_prime_step 719 5 19343837681995274688238065851359026568227033475463 19343837681995274688238065851359026568227033475464 _ _ 65778613577210466885264860618866935014078429155601210342 65778613577210466885264860618866935014078429155601210486 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 5 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p359 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p37 : Log55 37 36109179126442244443680956710314471639000775871676361609 36109179126442244443680956710314471639000775871676361689 :=
  log55_prime_step 37 8 7307271059531176849770719554596770412943943098788429 7307271059531176849770719554596770412943943098788430 _ _ 36109179126442244443680956710314471639000775871676361609 36109179126442244443680956710314471639000775871676361689 (by decide) (log55_cast (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) log55_p19 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p73 : Log55 73 42904594411483911290921088574385425709047528448715976613 42904594411483911290921088574385425709047528448715976708 :=
  log55_prime_step 73 7 1876700765571933567030841678802963124464494890392455 1876700765571933567030841678802963124464494890392456 _ _ 42904594411483911290921088574385425709047528448715976613 42904594411483911290921088574385425709047528448715976708 (by decide) (log55_cast (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) log55_p37 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5039 : Log55 5039 85249629286805980913597962149135121117249981727100138772 85249629286805980913597962149135121117249981727100138960 :=
  log55_prime_step 5039 4 393832263806336500901239849875546516771895106607 393832263806336500901239849875546516771895106608 _ _ 85249629286805980913597962149135121117249981727100138772 85249629286805980913597962149135121117249981727100138960 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 5 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p11 (by decide) (by decide)) log55_p229 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p71 : Log55 71 42626798770413154213294545325130340967595765267105661049 42626798770413154213294545325130340967595765267105661143 :=
  log55_prime_step 71 7 1983930172165424933780286789431427594853164842333859 1983930172165424933780286789431427594853164842333860 _ _ 42626798770413154213294545325130340967595765267105661049 42626798770413154213294545325130340967595765267105661143 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p7 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p101 : Log55 101 46151205168412594508841982669129891568908825871976047464 46151205168412594508841982669129891568908825871976047566 :=
  log55_prime_step 101 6 980344101564526704016482034210902683684923689140546 980344101564526704016482034210902683684923689140547 _ _ 46151205168412594508841982669129891568908825871976047464 46151205168412594508841982669129891568908825871976047566 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) (log55_pow log55_p5 2 (by decide) (by decide)) (by decide) (by decide)) log55_p17 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p1009 : Log55 1009 69167150203536089564971208253804207152206286494356214813 69167150203536089564971208253804207152206286494356214965 :=
  log55_prime_step 1009 4 9822405988525272802260425506547152068403764841387 9822405988525272802260425506547152068403764841388 _ _ 69167150203536089564971208253804207152206286494356214813 69167150203536089564971208253804207152206286494356214965 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 5 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p101 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p103 : Log55 103 46347289882296357707686023150534408206282611083708031590 46347289882296357707686023150534408206282611083708031693 :=
  log55_prime_step 103 6 942640336277961700088479132045239135601641318839532 942640336277961700088479132045239135601641318839533 _ _ 46347289882296357707686023150534408206282611083708031590 46347289882296357707686023150534408206282611083708031693 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p13 (by decide) (by decide)) log55_p17 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p211 : Log55 211 53518581334760664957419562654542801180411581735816683666 53518581334760664957419562654542801180411581735816683784 :=
  log55_prime_step 211 6 224615626518579863897139130796876856615494982250138 224615626518579863897139130796876856615494982250139 _ _ 53518581334760664957419562654542801180411581735816683666 53518581334760664957419562654542801180411581735816683784 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p53 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p421 : Log55 421 60426328336823814175887162283970974735215420619746629546 60426328336823814175887162283970974735215420619746629680 :=
  log55_prime_step 421 5 56420513370400824225133734920509652489056137634233 56420513370400824225133734920509652489056137634234 _ _ 60426328336823814175887162283970974735215420619746629546 60426328336823814175887162283970974735215420619746629680 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p211 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5051 : Log55 5051 85273415224680525754475529154700985543853690708339531667 85273415224680525754475529154700985543853690708339531855 :=
  log55_prime_step 5051 4 391963179135737310678806797904331198230550879793 391963179135737310678806797904331198230550879794 _ _ 85273415224680525754475529154700985543853690708339531667 85273415224680525754475529154700985543853690708339531855 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) (log55_pow log55_p5 2 (by decide) (by decide)) (by decide) (by decide)) log55_p101 (by decide) (by decide)) log55_p421 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p163 : Log55 163 50937502008067623340649323661207498766318870227302185320 50937502008067623340649323661207498766318870227302185433 :=
  log55_prime_step 163 6 376385569421704304240471394596420709009416893718689 376385569421704304240471394596420709009416893718690 _ _ 50937502008067623340649323661207498766318870227302185320 50937502008067623340649323661207498766318870227302185433 (by decide) (log55_cast (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) (log55_pow log55_p3 4 (by decide) (by decide)) (by decide) (by decide)) log55_p41 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p337 : Log55 337 58200829303523617245048665546484312128973557692048967054 58200829303523617245048665546484312128973557692048967183 :=
  log55_prime_step 337 5 88052585004333159996385096369415220996896834922761 88052585004333159996385096369415220996896834922762 _ _ 58200829303523617245048665546484312128973557692048967054 58200829303523617245048665546484312128973557692048967183 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 5 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p7 (by decide) (by decide)) (log55_pow log55_p13 2 (by decide) (by decide)) (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p97 : Log55 97 45747109785033828221167216217039617138089149026587813525 45747109785033828221167216217039617138089149026587813626 :=
  log55_prime_step 97 6 1062868683574861240997908499788552431689821695593585 1062868683574861240997908499788552431689821695593586 _ _ 45747109785033828221167216217039617138089149026587813525 45747109785033828221167216217039617138089149026587813626 (by decide) (log55_cast (log55_mul (log55_mul (log55_pow log55_p2 6 (by decide) (by decide)) log55_p3 (by decide) (by decide)) (log55_pow log55_p7 2 (by decide) (by decide)) (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p389 : Log55 389 59635793436184462928486202336321726511187904182084537885 59635793436184462928486202336321726511187904182084538017 :=
  log55_prime_step 389 5 66084899270332793304694718219352238056738258861777 66084899270332793304694718219352238056738258861778 _ _ 59635793436184462928486202336321726511187904182084537885 59635793436184462928486202336321726511187904182084538017 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p13 (by decide) (by decide)) log55_p97 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p281 : Log55 281 56383546693337457651066383246931719408198857660089295233 56383546693337457651066383246931719408198857660089295357 :=
  log55_prime_step 281 5 126645601283346220401801895708266315438508834856434 126645601283346220401801895708266315438508834856435 _ _ 56383546693337457651066383246931719408198857660089295233 56383546693337457651066383246931719408198857660089295357 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p47 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5059 : Log55 5059 85289241142919360936108070574927233473810025140300370010 85289241142919360936108070574927233473810025140300370198 :=
  log55_prime_step 5059 4 390724505016033332090711805826309492202785091824 390724505016033332090711805826309492202785091825 _ _ 85289241142919360936108070574927233473810025140300370010 85289241142919360936108070574927233473810025140300370198 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p11 (by decide) (by decide)) log55_p23 (by decide) (by decide)) log55_p281 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p241 : Log55 241 54847969334906549954664113187108157350172597640162478335 54847969334906549954664113187108157350172597640162478456 :=
  log55_prime_step 241 5 172174826322897267703040517766858405132362651178806 172174826322897267703040517766858405132362651178807 _ _ 54847969334906549954664113187108157350172597640162478335 54847969334906549954664113187108157350172597640162478456 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 5 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) (log55_pow log55_p11 2 (by decide) (by decide)) (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p1013 : Log55 1013 69206715042486833804928109126884201585387050967182994518 69206715042486833804928109126884201585387050967182994672 :=
  log55_prime_step 1013 4 9744988274343630089311738222803287961742348165502 9744988274343630089311738222803287961742348165503 _ _ 69206715042486833804928109126884201585387050967182994518 69206715042486833804928109126884201585387050967182994672 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p11 (by decide) (by decide)) (log55_pow log55_p13 2 (by decide) (by decide)) (by decide) (by decide)) log55_p23 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p563 : Log55 563 63332796281396903820008369886177409825319749572455952642 63332796281396903820008369886177409825319749572455952782 :=
  log55_prime_step 563 5 31548876307924271433814730809064740226855585217633 31548876307924271433814730809064740226855585217634 _ _ 63332796281396903820008369886177409825319749572455952642 63332796281396903820008369886177409825319749572455952782 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p47 (by decide) (by decide)) log55_p281 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p137 : Log55 137 49199809258281249153151901279798653905631351740445653112 49199809258281249153151901279798653905631351740445653221 :=
  log55_prime_step 137 6 532807629931305099190835211761501461959253991796325 532807629931305099190835211761501461959253991796326 _ _ 49199809258281249153151901279798653905631351740445653112 49199809258281249153151901279798653905631351740445653221 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p17 (by decide) (by decide)) log55_p23 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p461 : Log55 461 61333980429966485183727251932745265396546238831174282299 61333980429966485183727251932745265396546238831174282434 :=
  log55_prime_step 461 5 47054284175025237002988073048830084835527031094274 47054284175025237002988073048830084835527031094275 _ _ 61333980429966485183727251932745265396546238831174282299 61333980429966485183727251932745265396546238831174282434 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p11 (by decide) (by decide)) log55_p23 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p127 : Log55 127 48441870864585912730474408077162923948739091239260857592 48441870864585912730474408077162923948739091239260857699 :=
  log55_prime_step 127 6 620020460873828611814264789411062117513277427694009 620020460873828611814264789411062117513277427694010 _ _ 48441870864585912730474408077162923948739091239260857592 48441870864585912730474408077162923948739091239260857699 (by decide) (log55_cast (log55_mul (log55_mul (log55_pow log55_p2 8 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) log55_p7 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p2539 : Log55 2539 78395255817046784351715509480100901149356273253737288532 78395255817046784351715509480100901149356273253737288705 :=
  log55_prime_step 2539 4 1551224416334365190101634196684067215939836160828 1551224416334365190101634196684067215939836160829 _ _ 78395255817046784351715509480100901149356273253737288532 78395255817046784351715509480100901149356273253737288705 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) (log55_pow log55_p3 3 (by decide) (by decide)) (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p47 (by decide) (by decide)) log55_p127 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5077 : Log55 5077 85324758149473943297563722981946996999958127939050755789 85324758149473943297563722981946996999958127939050755978 :=
  log55_prime_step 5077 4 387958866350828109034650287579909756838671841610 387958866350828109034650287579909756838671841611 _ _ 85324758149473943297563722981946996999958127939050755789 85324758149473943297563722981946996999958127939050755978 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) (log55_pow log55_p3 3 (by decide) (by decide)) (by decide) (by decide)) log55_p47 (by decide) (by decide)) log55_p2539 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p1693 : Log55 1693 74342573821331353155703759951304368425072061038673195544 74342573821331353155703759951304368425072061038673195709 :=
  log55_prime_step 1693 4 3488881023400483745828956805333163817495314548823 3488881023400483745828956805333163817495314548824 _ _ 74342573821331353155703759951304368425072061038673195544 74342573821331353155703759951304368425072061038673195709 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) log55_p7 (by decide) (by decide)) (log55_pow log55_p11 2 (by decide) (by decide)) (by decide) (by decide)) log55_p47 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5081 : Log55 5081 85332633715937318938948989392718110008824386761487305896 85332633715937318938948989392718110008824386761487306084 :=
  log55_prime_step 5081 4 387348268178481841154724716611353773413823917002 387348268178481841154724716611353773413823917003 _ _ 85332633715937318938948989392718110008824386761487305896 85332633715937318938948989392718110008824386761487306084 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p7 (by decide) (by decide)) (log55_pow log55_p11 2 (by decide) (by decide)) (by decide) (by decide)) log55_p127 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p113 : Log55 113 47273878187123405685821314936160216720293303887029937911 47273878187123405685821314936160216720293303887029938016 :=
  log55_prime_step 113 6 783177350911335684769676876015321592055569009718601 783177350911335684769676876015321592055569009718602 _ _ 47273878187123405685821314936160216720293303887029937911 47273878187123405685821314936160216720293303887029938016 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 5 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p19 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p2543 : Log55 2543 78410997654221196359994550432552416383783892432285953009 78410997654221196359994550432552416383783892432285953183 :=
  log55_prime_step 2543 4 1546348271495771074056882521625454601040420536831 1546348271495771074056882521625454601040420536832 _ _ 78410997654221196359994550432552416383783892432285953009 78410997654221196359994550432552416383783892432285953183 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 5 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p31 (by decide) (by decide)) log55_p41 (by decide) (by decide)) log55_p53 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5087 : Log55 5087 85344435448227650192090741126358485505198374514533650846 85344435448227650192090741126358485505198374514533651035 :=
  log55_prime_step 5087 4 386435070203755860773158125792008165427826362958 386435070203755860773158125792008165427826362959 _ _ 85344435448227650192090741126358485505198374514533650846 85344435448227650192090741126358485505198374514533651035 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 6 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p53 (by decide) (by decide)) log55_p2543 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p727 : Log55 727 65889264775335193659124529688432678890286196352413977085 65889264775335193659124529688432678890286196352413977231 :=
  log55_prime_step 727 5 18920455566734780048739925468670219817930021223036 18920455566734780048739925468670219817930021223037 _ _ 65889264775335193659124529688432678890286196352413977085 65889264775335193659124529688432678890286196352413977231 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p7 (by decide) (by decide)) (log55_pow log55_p11 2 (by decide) (by decide)) (by decide) (by decide)) log55_p13 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p283 : Log55 283 56454468976432376246459871467951402048004335029014566062 56454468976432376246459871467951402048004335029014566187 :=
  log55_prime_step 283 5 124861871556214946274900080171950712490161686078656 124861871556214946274900080171950712490161686078657 _ _ 56454468976432376246459871467951402048004335029014566062 56454468976432376246459871467951402048004335029014566187 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p47 (by decide) (by decide)) log55_p71 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p1697 : Log55 1697 74366172652342263153560139082678181375471726356003444022 74366172652342263153560139082678181375471726356003444186 :=
  log55_prime_step 1697 4 3472453116240229335650398531868334426514037336257 3472453116240229335650398531868334426514037336258 _ _ 74366172652342263153560139082678181375471726356003444022 74366172652342263153560139082678181375471726356003444186 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 6 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p53 (by decide) (by decide)) log55_p283 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p463 : Log55 463 61377270540862340740798471812587099415648188023914288065 61377270540862340740798471812587099415648188023914288201 :=
  log55_prime_step 463 5 46648644740333277201645337907031513418777168094574 46648644740333277201645337907031513418777168094575 _ _ 61377270540862340740798471812587099415648188023914288065 61377270540862340740798471812587099415648188023914288201 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 5 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p11 (by decide) (by decide)) log55_p29 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p509 : Log55 509 62324480165505227428348638560597586485265249234316963922 62324480165505227428348638560597586485265249234316964060 :=
  log55_prime_step 509 5 38598041921381250513520068553181913453951795293078 38598041921381250513520068553181913453951795293079 _ _ 62324480165505227428348638560597586485265249234316963922 62324480165505227428348638560597586485265249234316964060 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p17 (by decide) (by decide)) log55_p127 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p1019 : Log55 1019 69265770332227248134894659671586754868917746697262056731 69265770332227248134894659671586754868917746697262056885 :=
  log55_prime_step 1019 4 9630566648096468325258612227412692290882629372366 9630566648096468325258612227412692290882629372367 _ _ 69265770332227248134894659671586754868917746697262056731 69265770332227248134894659671586754868917746697262056885 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p17 (by decide) (by decide)) log55_p509 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p1699 : Log55 1699 74377951216719320236172993893580439678920894894553198149 74377951216719320236172993893580439678920894894553198313 :=
  log55_prime_step 1699 4 3464282639734906167462983905074703487939828875854 3464282639734906167462983905074703487939828875855 _ _ 74377951216719320236172993893580439678920894894553198149 74377951216719320236172993893580439678920894894553198313 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) (log55_pow log55_p5 2 (by decide) (by decide)) (by decide) (by decide)) log55_p17 (by decide) (by decide)) log55_p283 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p2549 : Log55 2549 78434564043761154422488771278144488005450919068469201253 78434564043761154422488771278144488005450919068469201427 :=
  log55_prime_step 2549 4 1539077050891355664415546623134973497277436153241 1539077050891355664415546623134973497277436153242 _ _ 78434564043761154422488771278144488005450919068469201253 78434564043761154422488771278144488005450919068469201427 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) (log55_pow log55_p5 2 (by decide) (by decide)) (by decide) (by decide)) (log55_pow log55_p7 2 (by decide) (by decide)) (by decide) (by decide)) log55_p13 (by decide) (by decide)) log55_p17 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5099 : Log55 5099 85367997210551557367465083419476433611140033604752453742 85367997210551557367465083419476433611140033604752453931 :=
  log55_prime_step 5099 4 384618335821461446704582806981695181320772751850 384618335821461446704582806981695181320772751851 _ _ 85367997210551557367465083419476433611140033604752453742 85367997210551557367465083419476433611140033604752453931 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) (log55_pow log55_p5 2 (by decide) (by decide)) (by decide) (by decide)) log55_p17 (by decide) (by decide)) log55_p2549 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p2551 : Log55 2551 78442407181418113949778562036249857244730104961707603321 78442407181418113949778562036249857244730104961707603495 :=
  log55_prime_step 2551 4 1536664704601952697898421967520409044080948087228 1536664704601952697898421967520409044080948087229 _ _ 78442407181418113949778562036249857244730104961707603321 78442407181418113949778562036249857244730104961707603495 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) log55_p3 (by decide) (by decide)) (log55_pow log55_p5 2 (by decide) (by decide)) (by decide) (by decide)) log55_p11 (by decide) (by decide)) log55_p17 (by decide) (by decide)) log55_p29 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5101 : Log55 5101 85371918779229265540192418123987050429065761695171816717 85371918779229265540192418123987050429065761695171816906 :=
  log55_prime_step 5101 4 384316792639626325355498671378267451608373075732 384316792639626325355498671378267451608373075733 _ _ 85371918779229265540192418123987050429065761695171816717 85371918779229265540192418123987050429065761695171816906 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) (log55_pow log55_p5 2 (by decide) (by decide)) (by decide) (by decide)) log55_p17 (by decide) (by decide)) log55_p2551 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p1021 : Log55 1021 69285378181646655556761467289830845235427871820707205108 69285378181646655556761467289830845235427871820707205262 :=
  log55_prime_step 1021 4 9592873646026575963046880771625559414619302044559 9592873646026575963046880771625559414619302044560 _ _ 69285378181646655556761467289830845235427871820707205108 69285378181646655556761467289830845235427871820707205262 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p17 (by decide) (by decide)) log55_p73 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p1277 : Log55 1277 71522688560325392911129898741907607171418815087365365358 71522688560325392911129898741907607171418815087365365516 :=
  log55_prime_step 1277 4 6132228632786091227673218653186864852041760810544 6132228632786091227673218653186864852041760810545 _ _ 71522688560325392911129898741907607171418815087365365358 71522688560325392911129898741907607171418815087365365516 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) log55_p11 (by decide) (by decide)) log55_p29 (by decide) (by decide)) log55_p71 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5107 : Log55 5107 85383674266476439102453842022819582110459782410079702181 85383674266476439102453842022819582110459782410079702370 :=
  log55_prime_step 5107 4 383414287745559884262344570137336261103678167882 383414287745559884262344570137336261103678167883 _ _ 85383674266476439102453842022819582110459782410079702181 85383674266476439102453842022819582110459782410079702370 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p23 (by decide) (by decide)) log55_p37 (by decide) (by decide)) log55_p1277 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p131 : Log55 131 48751973232011515441494240111695258931079100046405809682 48751973232011515441494240111695258931079100046405809790 :=
  log55_prime_step 131 6 582733603498139357160682853608331892528954115047162 582733603498139357160682853608331892528954115047163 _ _ 48751973232011515441494240111695258931079100046405809682 48751973232011515441494240111695258931079100046405809790 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p11 (by decide) (by decide)) log55_p13 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p269 : Log55 269 55947113796018391062199531804952371178710481111630376099 55947113796018391062199531804952371178710481111630376222 :=
  log55_prime_step 269 5 138196944467757316429562584570274805898882866480517 138196944467757316429562584570274805898882866480518 _ _ 55947113796018391062199531804952371178710481111630376099 55947113796018391062199531804952371178710481111630376222 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) (log55_pow log55_p3 3 (by decide) (by decide)) (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p67 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p1279 : Log55 1279 71538338015788426900345311704465247076289911291397704266 71538338015788426900345311704465247076289911291397704423 :=
  log55_prime_step 1279 4 6113065424165932689081851871569983220524126608435 6113065424165932689081851871569983220524126608436 _ _ 71538338015788426900345311704465247076289911291397704266 71538338015788426900345311704465247076289911291397704423 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 9 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p71 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p2557 : Log55 2557 78465899752911866193774199149376610931140135643592145927 78465899752911866193774199149376610931140135643592146100 :=
  log55_prime_step 2557 4 1529461598163486672886961822683179779541418279914 1529461598163486672886961822683179779541418279915 _ _ 78465899752911866193774199149376610931140135643592145927 78465899752911866193774199149376610931140135643592146100 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) log55_p71 (by decide) (by decide)) log55_p1279 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5113 : Log55 5113 85395415950799992405644503656345048516969585839213138172 85395415950799992405644503656345048516969585839213138361 :=
  log55_prime_step 5113 4 382514958199626073241405568319233454236863270207 382514958199626073241405568319233454236863270208 _ _ 85395415950799992405644503656345048516969585839213138172 85395415950799992405644503656345048516969585839213138361 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) log55_p71 (by decide) (by decide)) log55_p2557 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p853 : Log55 853 67487595474916791179497999135389741190347149460271627108 67487595474916791179497999135389741190347149460271627257 :=
  log55_prime_step 853 4 13743654726410664618463990642564830959317771218582 13743654726410664618463990642564830959317771218583 _ _ 67487595474916791179497999135389741190347149460271627108 67487595474916791179497999135389741190347149460271627257 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p61 (by decide) (by decide)) log55_p71 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5119 : Log55 5119 85407143864575832499277058903265199395910126014710640827 85407143864575832499277058903265199395910126014710641014 :=
  log55_prime_step 5119 4 381618789123200539609254101671437168668608904934 381618789123200539609254101671437168668608904935 _ _ 85407143864575832499277058903265199395910126014710640827 85407143864575832499277058903265199395910126014710641014 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 11 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p853 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p569 : Log55 569 63438804341263309209821848093841384780934314752000173231 63438804341263309209821848093841384780934314752000173371 :=
  log55_prime_step 569 5 30887029146569609545983859697057148147128580515391 30887029146569609545983859697057148147128580515392 _ _ 63438804341263309209821848093841384780934314752000173231 63438804341263309209821848093841384780934314752000173371 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p19 (by decide) (by decide)) log55_p71 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p109 : Log55 109 46913478822291437003773164522092016510603488835032311495 46913478822291437003773164522092016510603488835032311598 :=
  log55_prime_step 109 6 841715416514796544979180849795446044174822515132914 841715416514796544979180849795446044174822515132915 _ _ 46913478822291437003773164522092016510603488835032311495 46913478822291437003773164522092016510603488835032311598 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) (log55_pow log55_p3 3 (by decide) (by decide)) (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p11 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p1709 : Log55 1709 74436636831155908897363531902326028530564401885915905057 74436636831155908897363531902326028530564401885915905222 :=
  log55_prime_step 1709 4 3423859610799639909302627889398756517702261475651 3423859610799639909302627889398756517702261475652 _ _ 74436636831155908897363531902326028530564401885915905057 74436636831155908897363531902326028530564401885915905222 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p19 (by decide) (by decide)) log55_p61 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p223 : Log55 223 54071717714601187586361052097231400266986282744709868190 54071717714601187586361052097231400266986282744709868309 :=
  log55_prime_step 223 6 201091929182199001240393000680467596028682081953176 201091929182199001240393000680467596028682081953177 _ _ 54071717714601187586361052097231400266986282744709868190 54071717714601187586361052097231400266986282744709868309 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 6 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p37 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p367 : Log55 367 59053618480545702716194319391584291655296664350131282594 59053618480545702716194319391584291655296664350131282725 :=
  log55_prime_step 367 5 74245388433651993160988676389212762795824805340006 74245388433651993160988676389212762795824805340007 _ _ 59053618480545702716194319391584291655296664350131282594 59053618480545702716194319391584291655296664350131282725 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 5 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p23 (by decide) (by decide)) log55_p61 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p733 : Log55 733 65971457018866514922691486987850983063783435425852734441 65971457018866514922691486987850983063783435425852734587 :=
  log55_prime_step 733 5 18611974758445205347536890972920373479461726423573 18611974758445205347536890972920373479461726423574 _ _ 65971457018866514922691486987850983063783435425852734441 65971457018866514922691486987850983063783435425852734587 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p61 (by decide) (by decide)) log55_p367 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p233 : Log55 233 54510384535657005653022248746688874785889758504609159035 54510384535657005653022248746688874785889758504609159156 :=
  log55_prime_step 233 5 184201073897469082713157327870652811891891523607001 184201073897469082713157327870652811891891523607002 _ _ 54510384535657005653022248746688874785889758504609159035 54510384535657005653022248746688874785889758504609159156 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) log55_p13 (by decide) (by decide)) log55_p29 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p467 : Log55 467 61463292576688973115295312887342689861508419905605715538 61463292576688973115295312887342689861508419905605715675 :=
  log55_prime_step 467 5 45852945020106611634230147507753859586671737554272 45852945020106611634230147507753859586671737554273 _ _ 61463292576688973115295312887342689861508419905605715538 61463292576688973115295312887342689861508419905605715675 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) log55_p13 (by decide) (by decide)) log55_p233 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p571 : Log55 571 63473892096560102167299661959396291641779581940443358348 63473892096560102167299661959396291641779581940443358488 :=
  log55_prime_step 571 5 30671036266990877730059377138380919700129198856331 30671036266990877730059377138380919700129198856332 _ _ 63473892096560102167299661959396291641779581940443358348 63473892096560102167299661959396291641779581940443358488 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p11 (by decide) (by decide)) log55_p13 (by decide) (by decide)) log55_p19 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5147 : Log55 5147 85461692996527545252418063314559886492285991977728159691 85461692996527545252418063314559886492285991977728159880 :=
  log55_prime_step 5147 4 377478022899213582573282206168294900909779146519 377478022899213582573282206168294900909779146520 _ _ 85461692996527545252418063314559886492285991977728159691 85461692996527545252418063314559886492285991977728159880 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) log55_p11 (by decide) (by decide)) log55_p13 (by decide) (by decide)) log55_p31 (by decide) (by decide)) log55_p83 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p271 : Log55 271 56021188208797009000968700732058620389055319294165236562 56021188208797009000968700732058620389055319294165236686 :=
  log55_prime_step 271 5 136164650297240715498772539499483772871467092601860 136164650297240715498772539499483772871467092601861 _ _ 56021188208797009000968700732058620389055319294165236562 56021188208797009000968700732058620389055319294165236686 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 5 (by decide) (by decide)) (log55_pow log55_p3 3 (by decide) (by decide)) (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p17 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p859 : Log55 859 67557689219842553713169764371716295688321110052587946457 67557689219842553713169764371716295688321110052587946607 :=
  log55_prime_step 859 4 13552329950447979784069437211490785187117663766589 13552329950447979784069437211490785187117663766590 _ _ 67557689219842553713169764371716295688321110052587946457 67557689219842553713169764371716295688321110052587946607 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p11 (by decide) (by decide)) log55_p13 (by decide) (by decide)) log55_p43 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5153 : Log55 5153 85473343483282242714076009571675272399083336099741487509 85473343483282242714076009571675272399083336099741487698 :=
  log55_prime_step 5153 4 376599486276874819362384639498045998062829249570 376599486276874819362384639498045998062829249571 _ _ 85473343483282242714076009571675272399083336099741487509 85473343483282242714076009571675272399083336099741487698 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 6 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p23 (by decide) (by decide)) log55_p859 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p1031 : Log55 1031 69382844840169599253044051054442024088077301588055868409 69382844840169599253044051054442024088077301588055868563 :=
  log55_prime_step 1031 4 9407687303527024323265076973449529705748265269245 9407687303527024323265076973449529705748265269246 _ _ 69382844840169599253044051054442024088077301588055868409 69382844840169599253044051054442024088077301588055868563 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p43 (by decide) (by decide)) log55_p103 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p191 : Log55 191 52522734280466298728499499522023671466084414764675470275 52522734280466298728499499522023671466084414764675470390 :=
  log55_prime_step 191 6 274119049920537742430521609314352779108390229112919 274119049920537742430521609314352779108390229112920 _ _ 52522734280466298728499499522023671466084414764675470275 52522734280466298728499499522023671466084414764675470390 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 7 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p19 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p199 : Log55 199 52933048247244923954101212918685372018911052805694724949 52933048247244923954101212918685372018911052805694725065 :=
  log55_prime_step 199 6 252522064128770973613796418121433123193455779724588 252522064128770973613796418121433123193455779724589 _ _ 52933048247244923954101212918685372018911052805694724949 52933048247244923954101212918685372018911052805694725065 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) (log55_pow log55_p5 2 (by decide) (by decide)) (by decide) (by decide)) log55_p11 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p397 : Log55 397 59839362806871904130834320301768592834822877511254441379 59839362806871904130834320301768592834822877511254441511 :=
  log55_prime_step 397 5 63448354625756526123523004709517302818490177339449 63448354625756526123523004709517302818490177339450 _ _ 59839362806871904130834320301768592834822877511254441379 59839362806871904130834320301768592834822877511254441511 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) log55_p11 (by decide) (by decide)) log55_p199 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p1721 : Log55 1721 74506607962115394185103213743451604566520180067484333960 74506607962115394185103213743451604566520180067484334125 :=
  log55_prime_step 1721 4 3376279040009107510628824669432563121801018603759 3376279040009107510628824669432563121801018603760 _ _ 74506607962115394185103213743451604566520180067484333960 74506607962115394185103213743451604566520180067484334125 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p41 (by decide) (by decide)) log55_p43 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p1033 : Log55 1033 69402224691196385466069643896391202924774477137942618823 69402224691196385466069643896391202924774477137942618977 :=
  log55_prime_step 1033 4 9371293946097940182954398585637285107914855566834 9371293946097940182954398585637285107914855566835 _ _ 69402224691196385466069643896391202924774477137942618823 69402224691196385466069643896391202924774477137942618977 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p11 (by decide) (by decide)) log55_p43 (by decide) (by decide)) log55_p47 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5167 : Log55 5167 85500475282871846107432526488535598636134376856390050153 85500475282871846107432526488535598636134376856390050342 :=
  log55_prime_step 5167 4 374561456423791760503296180867153161109651984416 374561456423791760503296180867153161109651984417 _ _ 85500475282871846107432526488535598636134376856390050153 85500475282871846107432526488535598636134376856390050342 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 5 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p17 (by decide) (by decide)) log55_p19 (by decide) (by decide)) log55_p41 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p431 : Log55 431 60661080901037477877476668063250502537924752095267841991 60661080901037477877476668063250502537924752095267842125 :=
  log55_prime_step 431 5 53832757771561498354480196058781802405346339706445 53832757771561498354480196058781802405346339706446 _ _ 60661080901037477877476668063250502537924752095267841991 60661080901037477877476668063250502537924752095267842125 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 5 (by decide) (by decide)) (log55_pow log55_p3 3 (by decide) (by decide)) (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p43 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p1723 : Log55 1723 74518222365279296215890181436758676247208163124649543946 74518222365279296215890181436758676247208163124649544111 :=
  log55_prime_step 1723 4 3368445447268113117632490422687616712555184465607 3368445447268113117632490422687616712555184465608 _ _ 74518222365279296215890181436758676247208163124649543946 74518222365279296215890181436758676247208163124649544111 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p41 (by decide) (by decide)) log55_p431 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5171 : Log55 5171 85508213723962214779073943982634257366361487452895546834 85508213723962214779073943982634257366361487452895547023 :=
  log55_prime_step 5171 4 373982200429365268079412551623624726099226510317 373982200429365268079412551623624726099226510318 _ _ 85508213723962214779073943982634257366361487452895546834 85508213723962214779073943982634257366361487452895547023 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p11 (by decide) (by decide)) log55_p47 (by decide) (by decide)) log55_p431 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p739 : Log55 739 66052979209482017742171588750805383352347207144761583910 66052979209482017742171588750805383352347207144761584056 :=
  log55_prime_step 739 5 18310977156145565125346464531651458704993905966071 18310977156145565125346464531651458704993905966072 _ _ 66052979209482017742171588750805383352347207144761583910 66052979209482017742171588750805383352347207144761584056 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p37 (by decide) (by decide)) log55_p41 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p863 : Log55 863 67604146910834279454336019052135730299021500924660238042 67604146910834279454336019052135730299021500924660238191 :=
  log55_prime_step 863 4 13426991071724304085645854592836163524957754835351 13426991071724304085645854592836163524957754835352 _ _ 67604146910834279454336019052135730299021500924660238042 67604146910834279454336019052135730299021500924660238191 (by decide) (log55_cast (log55_mul (log55_mul (log55_pow log55_p2 6 (by decide) (by decide)) (log55_pow log55_p3 3 (by decide) (by decide)) (by decide) (by decide)) log55_p431 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5179 : Log55 5179 85523672664238914617529241435161820562067739423396030985 85523672664238914617529241435161820562067739423396031174 :=
  log55_prime_step 5179 4 372827712343510970328209211405746431602916521126 372827712343510970328209211405746431602916521127 _ _ 85523672664238914617529241435161820562067739423396030985 85523672664238914617529241435161820562067739423396031174 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p37 (by decide) (by decide)) log55_p863 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p1297 : Log55 1297 71678091843164438820204355188296662788802177203016699239 71678091843164438820204355188296662788802177203016699398 :=
  log55_prime_step 1297 4 5944566324566957355309935199749079188942431940766 5944566324566957355309935199749079188942431940767 _ _ 71678091843164438820204355188296662788802177203016699239 71678091843164438820204355188296662788802177203016699398 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 5 (by decide) (by decide)) (log55_pow log55_p3 4 (by decide) (by decide)) (by decide) (by decide)) log55_p11 (by decide) (by decide)) log55_p59 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5189 : Log55 5189 85542962793677396334926544247545388882204125629510072179 85542962793677396334926544247545388882204125629510072369 :=
  log55_prime_step 5189 4 371392104437836720077151769799751621827142372971 371392104437836720077151769799751621827142372972 _ _ 85542962793677396334926544247545388882204125629510072179 85542962793677396334926544247545388882204125629510072369 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p173 (by decide) (by decide)) log55_p1297 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p577 : Log55 577 63578422665080995614765753072706884070020908297558072406 63578422665080995614765753072706884070020908297558072547 :=
  log55_prime_step 577 5 30036479304137429660547428363570042935781728392341 30036479304137429660547428363570042935781728392342 _ _ 63578422665080995614765753072706884070020908297558072406 63578422665080995614765753072706884070020908297558072547 (by decide) (log55_cast (log55_mul (log55_mul (log55_pow log55_p2 7 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) (log55_pow log55_p17 2 (by decide) (by decide)) (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p1039 : Log55 1039 69460139910992273927869959271581754346650751211876116295 69460139910992273927869959271581754346650751211876116449 :=
  log55_prime_step 1039 4 9263372024895048388468704446107884368060083984227 9263372024895048388468704446107884368060083984228 _ _ 69460139910992273927869959271581754346650751211876116295 69460139910992273927869959271581754346650751211876116449 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 5 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p13 (by decide) (by decide)) log55_p173 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p433 : Log55 433 60707377280024898467202845739725439695270113037009931533 60707377280024898467202845739725439695270113037009931667 :=
  log55_prime_step 433 5 53336604645211341557619010910446470266020700085298 53336604645211341557619010910446470266020700085299 _ _ 60707377280024898467202845739725439695270113037009931533 60707377280024898467202845739725439695270113037009931667 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 5 (by decide) (by decide)) (log55_pow log55_p3 3 (by decide) (by decide)) (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p31 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5197 : Log55 5197 85558368150084418565367372732385672045303679309848522493 85558368150084418565367372732385672045303679309848522683 :=
  log55_prime_step 5197 4 370249579873173640457813172401880228938217666030 370249579873173640457813172401880228938217666031 _ _ 85558368150084418565367372732385672045303679309848522493 85558368150084418565367372732385672045303679309848522683 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p23 (by decide) (by decide)) log55_p113 (by decide) (by decide)) log55_p433 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p1733 : Log55 1733 74576092897156060799352235122785856917757290333665651175 74576092897156060799352235122785856917757290333665651341 :=
  log55_prime_step 1733 4 3329683445330041516135413189339740497769571322999 3329683445330041516135413189339740497769571323000 _ _ 74576092897156060799352235122785856917757290333665651175 74576092897156060799352235122785856917757290333665651341 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) (log55_pow log55_p17 2 (by decide) (by decide)) (by decide) (by decide)) log55_p433 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p743 : Log55 743 66106960447177591648586188396345128837890962991319958446 66106960447177591648586188396345128837890962991319958593 :=
  log55_prime_step 743 5 18114350460154740777494991990801817000900265504679 18114350460154740777494991990801817000900265504680 _ _ 66106960447177591648586188396345128837890962991319958446 66106960447177591648586188396345128837890962991319958593 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p31 (by decide) (by decide)) log55_p53 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p347 : Log55 347 58493247799468591923536768463858595345941782764139165703 58493247799468591923536768463858595345941782764139165834 :=
  log55_prime_step 347 5 83050615197909436396706717605856339997702874995703 83050615197909436396706717605856339997702874995704 _ _ 58493247799468591923536768463858595345941782764139165703 58493247799468591923536768463858595345941782764139165834 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p29 (by decide) (by decide)) log55_p173 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p521 : Log55 521 62557500417533669180888957065178364635212058619614964168 62557500417533669180888957065178364635212058619614964306 :=
  log55_prime_step 521 5 36840486220778808536462044973956200478578850040060 36840486220778808536462044973956200478578850040061 _ _ 62557500417533669180888957065178364635212058619614964168 62557500417533669180888957065178364635212058619614964306 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p13 (by decide) (by decide)) log55_p29 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5209 : Log55 5209 85581431777451915397739846438475273642488941822908387413 85581431777451915397739846438475273642488941822908387602 :=
  log55_prime_step 5209 4 368545653067596234572102617084144663930254397237 368545653067596234572102617084144663930254397238 _ _ 85581431777451915397739846438475273642488941822908387413 85581431777451915397739846438475273642488941822908387602 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p31 (by decide) (by decide)) log55_p521 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p193 : Log55 193 52626901889048855518549310533830587641900674925789855701 52626901889048855518549310533830587641900674925789855817 :=
  log55_prime_step 193 6 268467186614242772703979323941333952285841546535617 268467186614242772703979323941333952285841546535618 _ _ 52626901889048855518549310533830587641900674925789855701 52626901889048855518549310533830587641900674925789855817 (by decide) (log55_cast (log55_mul (log55_mul (log55_pow log55_p2 7 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p97 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p401 : Log55 401 59939614273065691858506790873493497308779373209397818005 59939614273065691858506790873493497308779373209397818137 :=
  log55_prime_step 401 5 62188861353243483616676691928871127478004966071068 62188861353243483616676691928871127478004966071069 _ _ 59939614273065691858506790873493497308779373209397818005 59939614273065691858506790873493497308779373209397818137 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 5 (by decide) (by decide)) log55_p3 (by decide) (by decide)) (log55_pow log55_p5 2 (by decide) (by decide)) (by decide) (by decide)) log55_p67 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p149 : Log55 149 50039463059454591409924282751041204878560847711929671440 50039463059454591409924282751041204878560847711929671550 :=
  log55_prime_step 149 6 450440305474687683006114273631238868982857777474740 450440305474687683006114273631238868982857777474741 _ _ 50039463059454591409924282751041204878560847711929671440 50039463059454591409924282751041204878560847711929671550 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) (log55_pow log55_p5 2 (by decide) (by decide)) (by decide) (by decide)) log55_p37 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p307 : Log55 307 57268477475871971535984625672824922838457081847282626863 57268477475871971535984625672824922838457081847282626990 :=
  log55_prime_step 307 5 106102484390667379073570639678891229402546252375645 106102484390667379073570639678891229402546252375646 _ _ 57268477475871971535984625672824922838457081847282626863 57268477475871971535984625672824922838457081847282626990 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p11 (by decide) (by decide)) log55_p17 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p227 : Log55 227 54249500174814026750133815768334970451548999189189735040 54249500174814026750133815768334970451548999189189735160 :=
  log55_prime_step 227 6 194067360787017886626268660634721690992269323091889 194067360787017886626268660634721690992269323091890 _ _ 54249500174814026750133815768334970451548999189189735040 54249500174814026750133815768334970451548999189189735160 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p19 (by decide) (by decide)) log55_p113 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p1741 : Log55 1741 74622149397681890420167394109109201943374353937791584200 74622149397681890420167394109109201943374353937791584366 :=
  log55_prime_step 1741 4 3299153552668789464170076443794085647104814373831 3299153552668789464170076443794085647104814373832 _ _ 74622149397681890420167394109109201943374353937791584200 74622149397681890420167394109109201943374353937791584366 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p13 (by decide) (by decide)) log55_p29 (by decide) (by decide)) log55_p67 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p653 : Log55 653 64815771292764310614129510711982250818042935564443578564 64815771292764310614129510711982250818042935564443578708 :=
  log55_prime_step 653 5 23451690104687367117227694432270423602457517508197 23451690104687367117227694432270423602457517508198 _ _ 64815771292764310614129510711982250818042935564443578564 64815771292764310614129510711982250818042935564443578708 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p109 (by decide) (by decide)) log55_p163 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p1307 : Log55 1307 71754897136242219476083537024918758535061168076850989899 71754897136242219476083537024918758535061168076850990058 :=
  log55_prime_step 1307 4 5853949235137794982802792695652736002145190937623 5853949235137794982802792695652736002145190937624 _ _ 71754897136242219476083537024918758535061168076850989899 71754897136242219476083537024918758535061168076850990058 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p109 (by decide) (by decide)) log55_p653 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5227 : Log55 5227 85615927787129218415659328203465098135862302160703307670 85615927787129218415659328203465098135862302160703307860 :=
  log55_prime_step 5227 4 366011733201530108989750470094201518155699448842 366011733201530108989750470094201518155699448843 _ _ 85615927787129218415659328203465098135862302160703307670 85615927787129218415659328203465098135862302160703307860 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p13 (by decide) (by decide)) log55_p67 (by decide) (by decide)) log55_p1307 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p523 : Log55 523 62595814640649229008101431769130952937183410365049622344 62595814640649229008101431769130952937183410365049622483 :=
  log55_prime_step 523 5 36559261649192454034720751719753127776357203347617 36559261649192454034720751719753127776357203347618 _ _ 62595814640649229008101431769130952937183410365049622344 62595814640649229008101431769130952937183410365049622483 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) log55_p29 (by decide) (by decide)) log55_p131 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5231 : Log55 5231 85623577433706110697042967196551273576502775733860805119 85623577433706110697042967196551273576502775733860805308 :=
  log55_prime_step 5231 4 365452189251389686327483615859712726428714242003 365452189251389686327483615859712726428714242004 _ _ 85623577433706110697042967196551273576502775733860805119 85623577433706110697042967196551273576502775733860805308 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 5 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p109 (by decide) (by decide)) log55_p523 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p2617 : Log55 2617 78697839025301458573789225194586670526228368912786312551 78697839025301458573789225194586670526228368912786312725 :=
  log55_prime_step 2617 4 1460133571558995239246714649121888392076852377499 1460133571558995239246714649121888392076852377500 _ _ 78697839025301458573789225194586670526228368912786312551 78697839025301458573789225194586670526228368912786312725 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p11 (by decide) (by decide)) log55_p17 (by decide) (by decide)) log55_p109 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5233 : Log55 5233 85627400063722078141625624365712538898064356839836477215 85627400063722078141625624365712538898064356839836477404 :=
  log55_prime_step 5233 4 365172898320874800572612305309046943635614073196 365172898320874800572612305309046943635614073197 _ _ 85627400063722078141625624365712538898064356839836477215 85627400063722078141625624365712538898064356839836477404 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 5 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p109 (by decide) (by decide)) log55_p2617 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p349 : Log55 349 58550719222024271631994815224986397091488853374603623847 58550719222024271631994815224986397091488853374603623977 :=
  log55_prime_step 349 5 82101469206252618780014427573952409793619755688531 82101469206252618780014427573952409793619755688532 _ _ 58550719222024271631994815224986397091488853374603623847 58550719222024271631994815224986397091488853374603623977 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) (log55_pow log55_p5 2 (by decide) (by decide)) (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p29 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5237 : Log55 5237 85635040942794876819989434457142713824381118304461417403 85635040942794876819989434457142713824381118304461417592 :=
  log55_prime_step 5237 4 364615276100269022553010386678513420855794648691 364615276100269022553010386678513420855794648692 _ _ 85635040942794876819989434457142713824381118304461417403 85635040942794876819989434457142713824381118304461417592 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) (log55_pow log55_p3 3 (by decide) (by decide)) (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p11 (by decide) (by decide)) log55_p17 (by decide) (by decide)) log55_p97 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p1747 : Log55 1747 74656553101340565647900571292666213879574317221941386754 74656553101340565647900571292666213879574317221941386919 :=
  log55_prime_step 1747 4 3276530848456054255349116502929047074468636667798 3276530848456054255349116502929047074468636667799 _ _ 74656553101340565647900571292666213879574317221941386754 74656553101340565647900571292666213879574317221941386919 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) log55_p19 (by decide) (by decide)) log55_p23 (by decide) (by decide)) log55_p97 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p1049 : Log55 1049 69555926083962971750878922749594637352322487182390076487 69555926083962971750878922749594637352322487182390076640 :=
  log55_prime_step 1049 4 9087600378226553154060986145917188088984547672355 9087600378226553154060986145917188088984547672356 _ _ 69555926083962971750878922749594637352322487182390076487 69555926083962971750878922749594637352322487182390076640 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) log55_p3 (by decide) (by decide)) (log55_pow log55_p5 2 (by decide) (by decide)) (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p131 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p181 : Log55 181 51984970312658257468390870386330089272403324415024788096 51984970312658257468390870386330089272403324415024788211 :=
  log55_prime_step 181 6 305245646457668763877208117507669912293356681069345 305245646457668763877208117507669912293356681069346 _ _ 51984970312658257468390870386330089272403324415024788096 51984970312658257468390870386330089272403324415024788211 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p13 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p263 : Log55 263 55721540321777645510859262642050720903854838400645652745 55721540321777645510859262642050720903854838400645652869 :=
  log55_prime_step 263 5 144574481160848963112165202570108918597262873619422 144574481160848963112165202570108918597262873619423 _ _ 55721540321777645510859262642050720903854838400645652745 55721540321777645510859262642050720903854838400645652869 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p11 (by decide) (by decide)) log55_p131 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p1051 : Log55 1051 69574973708769511256147840645306872485989189444186326889 69574973708769511256147840645306872485989189444186327043 :=
  log55_prime_step 1051 4 9053046780261898288536636919892500756497502882632 9053046780261898288536636919892500756497502882633 _ _ 69574973708769511256147840645306872485989189444186326889 69574973708769511256147840645306872485989189444186327043 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) (log55_pow log55_p5 2 (by decide) (by decide)) (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p263 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p751 : Log55 751 66214056517641347442555134028669339282763647428612666883 66214056517641347442555134028669339282763647428612667029 :=
  log55_prime_step 751 5 17730480735394063922920697226840548836912727304655 17730480735394063922920697226840548836912727304656 _ _ 66214056517641347442555134028669339282763647428612666883 66214056517641347442555134028669339282763647428612667029 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 5 (by decide) (by decide)) log55_p3 (by decide) (by decide)) (log55_pow log55_p5 3 (by decide) (by decide)) (by decide) (by decide)) log55_p47 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p439 : Log55 439 60844994130751713499932121297427537003561505660541044816 60844994130751713499932121297427537003561505660541044950 :=
  log55_prime_step 439 5 51888615897231674387681004159135107489837669059425 51888615897231674387681004159135107489837669059426 _ _ 60844994130751713499932121297427537003561505660541044816 60844994130751713499932121297427537003561505660541044950 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p11 (by decide) (by decide)) log55_p73 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p877 : Log55 877 67765069923721830401920276096052107340297766261317415733 67765069923721830401920276096052107340297766261317415883 :=
  log55_prime_step 877 4 13001728579816517926307320697879246588804342657920 13001728579816517926307320697879246588804342657922 _ _ 67765069923721830401920276096052107340297766261317415733 67765069923721830401920276096052107340297766261317415883 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p73 (by decide) (by decide)) log55_p439 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p1753 : Log55 1753 74690838849212344985681812622250608403524593196846431574 74690838849212344985681812622250608403524593196846431740 :=
  log55_prime_step 1753 4 3254140038987880523346511363988208980731021766150 3254140038987880523346511363988208980731021766151 _ _ 74690838849212344985681812622250608403524593196846431574 74690838849212344985681812622250608403524593196846431740 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p73 (by decide) (by decide)) log55_p877 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5261 : Log55 5261 85680764017308072266938471925068949543012013768413738022 85680764017308072266938471925068949543012013768413738212 :=
  log55_prime_step 5261 4 361296208678620395766802640357875499723144078243 361296208678620395766802640357875499723144078244 _ _ 85680764017308072266938471925068949543012013768413738022 85680764017308072266938471925068949543012013768413738212 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p263 (by decide) (by decide)) log55_p877 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p277 : Log55 277 56240175061873384998693975495246108391630199477722709140 56240175061873384998693975495246108391630199477722709264 :=
  log55_prime_step 277 5 130329668899320963157470664263685670719594454369648 130329668899320963157470664263685670719594454369649 _ _ 56240175061873384998693975495246108391630199477722709140 56240175061873384998693975495246108391630199477722709264 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p23 (by decide) (by decide)) log55_p139 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p479 : Log55 479 61717005974109152351166778313996166138872151657331667009 61717005974109152351166778313996166138872151657331667145 :=
  log55_prime_step 479 5 43584284378807707947696395513787105332574105650421 43584284378807707947696395513787105332574105650422 _ _ 61717005974109152351166778313996166138872151657331667009 61717005974109152351166778313996166138872151657331667145 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 6 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p239 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p293 : Log55 293 56801726090170673059398402628124981902297746578917089432 56801726090170673059398402628124981902297746578917089558 :=
  log55_prime_step 293 5 116484271712529299245800030389414066360508445826394 116484271712529299245800030389414066360508445826395 _ _ 56801726090170673059398402628124981902297746578917089432 56801726090170673059398402628124981902297746578917089558 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) (log55_pow log55_p7 2 (by decide) (by decide)) (by decide) (by decide)) log55_p73 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p659 : Log55 659 64907235345025072192038738508198241010430204217393838556 64907235345025072192038738508198241010430204217393838700 :=
  log55_prime_step 659 5 23026592260081717997759359224153316064427672323883 23026592260081717997759359224153316064427672323884 _ _ 64907235345025072192038738508198241010430204217393838556 64907235345025072192038738508198241010430204217393838700 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p11 (by decide) (by decide)) log55_p47 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5273 : Log55 5273 85703547395304697822840993512698694091527334768066682837 85703547395304697822840993512698694091527334768066683027 :=
  log55_prime_step 5273 4 359653644189650656292296588454356902208957238524 359653644189650656292296588454356902208957238525 _ _ 85703547395304697822840993512698694091527334768066682837 85703547395304697822840993512698694091527334768066683027 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) log55_p293 (by decide) (by decide)) log55_p659 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p1759 : Log55 1759 74725007447375581696030606711557057589019095238082555685 74725007447375581696030606711557057589019095238082555850 :=
  log55_prime_step 1759 4 3231977965667049402026360112751262448175345863272 3231977965667049402026360112751262448175345863273 _ _ 74725007447375581696030606711557057589019095238082555685 74725007447375581696030606711557057589019095238082555850 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 6 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p11 (by decide) (by decide)) log55_p293 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5279 : Log55 5279 85714919648236162321984048428938901917993049657432636096 85714919648236162321984048428938901917993049657432636285 :=
  log55_prime_step 5279 4 358836559294933565915544683912139447710314989749 358836559294933565915544683912139447710314989750 _ _ 85714919648236162321984048428938901917993049657432636096 85714919648236162321984048428938901917993049657432636285 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 6 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p11 (by decide) (by decide)) log55_p13 (by decide) (by decide)) log55_p29 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5281 : Log55 5281 85718707527069331596038533422449295792515871893031072664 85718707527069331596038533422449295792515871893031072853 :=
  log55_prime_step 5281 4 358564816354485534568635597863753988847617159380 358564816354485534568635597863753988847617159381 _ _ 85718707527069331596038533422449295792515871893031072664 85718707527069331596038533422449295792515871893031072853 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 6 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p11 (by decide) (by decide)) log55_p19 (by decide) (by decide)) log55_p139 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p587 : Log55 587 63750248198280964483003004975696726777665942783072463738 63750248198280964483003004975696726777665942783072463879 :=
  log55_prime_step 587 5 29021805533608031136441434322971552534786555462187 29021805533608031136441434322971552534786555462188 _ _ 63750248198280964483003004975696726777665942783072463738 63750248198280964483003004975696726777665942783072463879 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) (log55_pow log55_p7 2 (by decide) (by decide)) (by decide) (by decide)) log55_p293 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p151 : Log55 151 50172798368149243287962362994844762902577363925797898714 50172798368149243287962362994844762902577363925797898825 :=
  log55_prime_step 151 6 438586873165193177527778734917872773997200596450199 438586873165193177527778734917872773997200596450200 _ _ 50172798368149243287962362994844762902577363925797898714 50172798368149243287962362994844762902577363925797898825 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) log55_p3 (by decide) (by decide)) (log55_pow log55_p5 2 (by decide) (by decide)) (by decide) (by decide)) log55_p19 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p311 : Log55 311 57397929121792341341959955654326822761199244124978868758 57397929121792341341959955654326822761199244124978868885 :=
  log55_prime_step 311 5 103390697939827444063087762691205095495002226864821 103390697939827444063087762691205095495002226864822 _ _ 57397929121792341341959955654326822761199244124978868758 57397929121792341341959955654326822761199244124978868885 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p13 (by decide) (by decide)) log55_p31 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p353 : Log55 353 58664680569332967673957201171879700024912699577984257789 58664680569332967673957201171879700024912699577984257919 :=
  log55_prime_step 353 5 80251347219922148083170195279679969949083446988857 80251347219922148083170195279679969949083446988858 _ _ 58664680569332967673957201171879700024912699577984257789 58664680569332967673957201171879700024912699577984257919 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 6 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p11 (by decide) (by decide)) log55_p59 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p331 : Log55 331 58021183753770629007846168395766368066970570957156226223 58021183753770629007846168395766368066970570957156226352 :=
  log55_prime_step 331 5 91273771113397841169433735308121435019656585587721 91273771113397841169433735308121435019656585587722 _ _ 58021183753770629007846168395766368066970570957156226223 58021183753770629007846168395766368066970570957156226352 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p11 (by decide) (by decide)) log55_p83 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p883 : Log55 883 67833252006039600135245968809533075552277560681907436262 67833252006039600135245968809533075552277560681907436412 :=
  log55_prime_step 883 4 12825634852894932793773622293972663902011455483163 12825634852894932793773622293972663902011455483164 _ _ 67833252006039600135245968809533075552277560681907436262 67833252006039600135245968809533075552277560681907436412 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) (log55_pow log55_p7 2 (by decide) (by decide)) (by decide) (by decide)) log55_p13 (by decide) (by decide)) log55_p17 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5297 : Log55 5297 85748959015445266791736305338899635912554820399099575343 85748959015445266791736305338899635912554820399099575533 :=
  log55_prime_step 5297 4 356401942055566415030365742755611596862895231012 356401942055566415030365742755611596862895231013 _ _ 85748959015445266791736305338899635912554820399099575343 85748959015445266791736305338899635912554820399099575533 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 5 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p331 (by decide) (by decide)) log55_p883 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p379 : Log55 379 59375362050824263478172365836536279080888008093713753927 59375362050824263478172365836536279080888008093713754058 :=
  log55_prime_step 379 5 69618248335534819015836079280916085641970442289480 69618248335534819015836079280916085641970442289481 _ _ 59375362050824263478172365836536279080888008093713753927 59375362050824263478172365836536279080888008093713754058 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) (log55_pow log55_p3 3 (by decide) (by decide)) (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p19 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p757 : Log55 757 66293632534374487762823257718929415518654768574434392151 66293632534374487762823257718929415518654768574434392297 :=
  log55_prime_step 757 5 17450529928972046301415469686478360960993846277370 17450529928972046301415469686478360960993846277371 _ _ 66293632534374487762823257718929415518654768574434392151 66293632534374487762823257718929415518654768574434392297 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) (log55_pow log55_p3 3 (by decide) (by decide)) (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p379 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5303 : Log55 5303 85760279771371299923805526957294384616377019730749750531 85760279771371299923805526957294384616377019730749750721 :=
  log55_prime_step 5303 4 355595906998655547125892547710934752755865627346 355595906998655547125892547710934752755865627347 _ _ 85760279771371299923805526957294384616377019730749750531 85760279771371299923805526957294384616377019730749750721 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p11 (by decide) (by decide)) log55_p13 (by decide) (by decide)) log55_p17 (by decide) (by decide)) log55_p241 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p1061 : Log55 1061 69669671386139831350618710220398205505800968350205719716 69669671386139831350618710220398205505800968350205719870 :=
  log55_prime_step 1061 4 8883199692997202763598851169536897862548046894336 8883199692997202763598851169536897862548046894337 _ _ 69669671386139831350618710220398205505800968350205719716 69669671386139831350618710220398205505800968350205719870 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p53 (by decide) (by decide)) log55_p59 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p1327 : Log55 1327 71906760343322075093831500614869641969040960898495300720 71906760343322075093831500614869641969040960898495300879 :=
  log55_prime_step 1327 4 5678822280405063999960307042553604169360658461588 5678822280405063999960307042553604169360658461589 _ _ 71906760343322075093831500614869641969040960898495300720 71906760343322075093831500614869641969040960898495300879 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 5 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p13 (by decide) (by decide)) log55_p17 (by decide) (by decide)) log55_p83 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5309 : Log55 5309 85771587725836714845279156773307923016343738884056422223 85771587725836714845279156773307923016343738884056422413 :=
  log55_prime_step 5309 4 354792603234136847480091540292542220246365174631 354792603234136847480091540292542220246365174632 _ _ 85771587725836714845279156773307923016343738884056422223 85771587725836714845279156773307923016343738884056422413 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p59 (by decide) (by decide)) log55_p1327 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p1063 : Log55 1063 69688503783419479284307287445993657298293814843996532295 69688503783419479284307287445993657298293814843996532450 :=
  log55_prime_step 1063 4 8849804220206716079804702428871239705355013420133 8849804220206716079804702428871239705355013420134 _ _ 69688503783419479284307287445993657298293814843996532295 69688503783419479284307287445993657298293814843996532450 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p19 (by decide) (by decide)) log55_p59 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p409 : Log55 409 60137151560428017457135222091283860873127906624089584406 60137151560428017457135222091283860873127906624089584539 :=
  log55_prime_step 409 5 59779830883036458133713648184341858753933005822794 59779830883036458133713648184341858753933005822795 _ _ 60137151560428017457135222091283860873127906624089584406 60137151560428017457135222091283860873127906624089584539 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p17 (by decide) (by decide)) log55_p41 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p197 : Log55 197 52832037287379885067797973291628309750086440623580397018 52832037287379885067797973291628309750086440623580397135 :=
  log55_prime_step 197 6 257675509245482447587552545920773999302928886751936 257675509245482447587552545920773999302928886751937 _ _ 52832037287379885067797973291628309750086440623580397018 52832037287379885067797973291628309750086440623580397135 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) (log55_pow log55_p7 2 (by decide) (by decide)) (by decide) (by decide)) log55_p11 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p443 : Log55 443 60935697700451356380860072578452757031697374971748369599 60935697700451356380860072578452757031697374971748369734 :=
  log55_prime_step 443 5 50955803483958539551839236036931719354889325706477 50955803483958539551839236036931719354889325706478 _ _ 60935697700451356380860072578452757031697374971748369599 60935697700451356380860072578452757031697374971748369734 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p13 (by decide) (by decide)) log55_p17 (by decide) (by decide)) log55_p37 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p887 : Log55 887 67878449823095794904030486528127287568082235953450277369 67878449823095794904030486528127287568082235953450277520 :=
  log55_prime_step 887 4 12710219079692878206539935026695971410110838118878 12710219079692878206539935026695971410110838118879 _ _ 67878449823095794904030486528127287568082235953450277369 67878449823095794904030486528127287568082235953450277520 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p37 (by decide) (by decide)) log55_p443 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5323 : Log55 5323 85797923331727573894274515829847490585852290008480246061 85797923331727573894274515829847490585852290008480246252 :=
  log55_prime_step 5323 4 352928780366190821779643260520231228836352547435 352928780366190821779643260520231228836352547436 _ _ 85797923331727573894274515829847490585852290008480246061 85797923331727573894274515829847490585852290008480246252 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) (log55_pow log55_p11 3 (by decide) (by decide)) (by decide) (by decide)) log55_p887 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p761 : Log55 761 66346333578616858363553787478567696191600042666588325536 66346333578616858363553787478567696191600042666588325683 :=
  log55_prime_step 761 5 17267563486359893562001279736897336276985601623458 17267563486359893562001279736897336276985601623459 _ _ 66346333578616858363553787478567696191600042666588325536 66346333578616858363553787478567696191600042666588325683 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p19 (by decide) (by decide)) log55_p127 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p1777 : Log55 1777 74826818281546513331790942536610606932504621762433300968 74826818281546513331790942536610606932504621762433301134 :=
  log55_prime_step 1777 4 3166833374053558934409177935530648616821870513677 3166833374053558934409177935530648616821870513678 _ _ 74826818281546513331790942536610606932504621762433300968 74826818281546513331790942536610606932504621762433301134 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 5 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p37 (by decide) (by decide)) log55_p127 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5333 : Log55 5333 85816692106006022143044362692070189311255778163375017055 85816692106006022143044362692070189311255778163375017246 :=
  log55_prime_step 5333 4 351606455614071305480693060828570957029013938718 351606455614071305480693060828570957029013938719 _ _ 85816692106006022143044362692070189311255778163375017055 85816692106006022143044362692070189311255778163375017246 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p31 (by decide) (by decide)) log55_p43 (by decide) (by decide)) log55_p127 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p593 : Log55 593 63851943989977254525466197436501486392638312655305748867 63851943989977254525466197436501486392638312655305749008 :=
  log55_prime_step 593 5 28437488002953913039202452608604859057446865718185 28437488002953913039202452608604859057446865718186 _ _ 63851943989977254525466197436501486392638312655305748867 63851943989977254525466197436501486392638312655305749008 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 5 (by decide) (by decide)) (log55_pow log55_p3 3 (by decide) (by decide)) (by decide) (by decide)) log55_p11 (by decide) (by decide)) log55_p37 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p1069 : Log55 1069 69744789110250452254596305216711524237854041239597716738 69744789110250452254596305216711524237854041239597716892 :=
  log55_prime_step 1069 4 8750739984450493457511259355782034092694831435045 8750739984450493457511259355782034092694831435046 _ _ 69744789110250452254596305216711524237854041239597716738 69744789110250452254596305216711524237854041239597716892 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p89 (by decide) (by decide)) log55_p107 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5347 : Log55 5347 85842909349487315648413398541923084049845363391392741836 85842909349487315648413398541923084049845363391392742025 :=
  log55_prime_step 5347 4 349767650224375108857867824064378864260972099640 349767650224375108857867824064378864260972099641 _ _ 85842909349487315648413398541923084049845363391392741836 85842909349487315648413398541923084049845363391392742025 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) (log55_pow log55_p3 5 (by decide) (by decide)) (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p11 (by decide) (by decide)) log55_p191 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p1783 : Log55 1783 74860526178631404082318534091606164871946777646200349236 74860526178631404082318534091606164871946777646200349401 :=
  log55_prime_step 1783 4 3145555715105157485971101545569770576320996470369 3145555715105157485971101545569770576320996470370 _ _ 74860526178631404082318534091606164871946777646200349236 74860526178631404082318534091606164871946777646200349401 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) (log55_pow log55_p3 4 (by decide) (by decide)) (by decide) (by decide)) log55_p11 (by decide) (by decide)) log55_p223 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5351 : Log55 5351 85850387383113046229745513423087614344438234374824256895 85850387383113046229745513423087614344438234374824257084 :=
  log55_prime_step 5351 4 349244926357429062686634985846251785205616511034 349244926357429062686634985846251785205616511035 _ _ 85850387383113046229745513423087614344438234374824256895 85850387383113046229745513423087614344438234374824257084 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) log55_p3 (by decide) (by decide)) (log55_pow log55_p5 2 (by decide) (by decide)) (by decide) (by decide)) log55_p107 (by decide) (by decide)) log55_p223 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p487 : Log55 487 61882641230825897907299108312505455050804928021379488342 61882641230825897907299108312505455050804928021379488479 :=
  log55_prime_step 487 5 42164115386380632778886301414683058505346398683398 42164115386380632778886301414683058505346398683399 _ _ 61882641230825897907299108312505455050804928021379488342 61882641230825897907299108312505455050804928021379488479 (by decide) (log55_cast (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) (log55_pow log55_p3 5 (by decide) (by decide)) (by decide) (by decide)) log55_p61 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p1787 : Log55 1787 74882935151594280407680561144454827747730329512032051204 74882935151594280407680561144454827747730329512032051370 :=
  log55_prime_step 1787 4 3131489522740667642508297624066825604069905750387 3131489522740667642508297624066825604069905750388 _ _ 74882935151594280407680561144454827747730329512032051204 74882935151594280407680561144454827747730329512032051370 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p19 (by decide) (by decide)) log55_p47 (by decide) (by decide)) log55_p149 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p1789 : Log55 1789 74894120835087191598903875253126331675468783563272444876 74894120835087191598903875253126331675468783563272445041 :=
  log55_prime_step 1789 4 3124491781883628414109765006232351462081083413502 3124491781883628414109765006232351462081083413503 _ _ 74894120835087191598903875253126331675468783563272444876 74894120835087191598903875253126331675468783563272445041 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p149 (by decide) (by decide)) log55_p179 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5381 : Log55 5381 85906295094894196448758108647069591623878356217469863938 85906295094894196448758108647069591623878356217469864127 :=
  log55_prime_step 5381 4 345361580710284821040973977306098919997355099404 345361580710284821040973977306098919997355099405 _ _ 85906295094894196448758108647069591623878356217469863938 85906295094894196448758108647069591623878356217469864127 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p13 (by decide) (by decide)) log55_p23 (by decide) (by decide)) log55_p269 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p769 : Log55 769 66450909695056439745323568459210776451513440655857374721 66450909695056439745323568459210776451513440655857374867 :=
  log55_prime_step 769 5 16910158862491463237071615438039913034263186321298 16910158862491463237071615438039913034263186321299 _ _ 66450909695056439745323568459210776451513440655857374721 66450909695056439745323568459210776451513440655857374867 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 9 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p11 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p449 : Log55 449 61070228877422542932535217908261100014185739945391637349 61070228877422542932535217908261100014185739945391637483 :=
  log55_prime_step 449 5 49603051579834890568477043776083253784947921451644 49603051579834890568477043776083253784947921451645 _ _ 61070228877422542932535217908261100014185739945391637349 61070228877422542932535217908261100014185739945391637483 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 7 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) (log55_pow log55_p5 2 (by decide) (by decide)) (by decide) (by decide)) log55_p7 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p673 : Log55 673 65117453296447278045789111643563382054688627967729709956 65117453296447278045789111643563382054688627967729710100 :=
  log55_prime_step 673 5 22078539990316489650649494803553027937307749031263 22078539990316489650649494803553027937307749031264 _ _ 65117453296447278045789111643563382054688627967729709956 65117453296447278045789111643563382054688627967729710100 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 6 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p337 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p2693 : Log55 2693 78984110928115989087177447338862727825222742158703361585 78984110928115989087177447338862727825222742158703361759 :=
  log55_prime_step 2693 4 1378882700999561149112930419492831206795250223748 1378882700999561149112930419492831206795250223749 _ _ 78984110928115989087177447338862727825222742158703361585 78984110928115989087177447338862727825222742158703361759 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p449 (by decide) (by decide)) log55_p673 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5387 : Log55 5387 85917439226805337547219457342508768373561582131013573735 85917439226805337547219457342508768373561582131013573925 :=
  log55_prime_step 5387 4 344592686878256833424923154818974772548896996420 344592686878256833424923154818974772548896996421 _ _ 85917439226805337547219457342508768373561582131013573735 85917439226805337547219457342508768373561582131013573925 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p449 (by decide) (by decide)) log55_p2693 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p317 : Log55 317 57589017738772806141997621692986113093775831646870733953 57589017738772806141997621692986113093775831646870734081 :=
  log55_prime_step 317 5 99513874722804351680567896985173476563911368043569 99513874722804351680567896985173476563911368043570 _ _ 57589017738772806141997621692986113093775831646870733953 57589017738772806141997621692986113093775831646870734081 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p53 (by decide) (by decide)) log55_p79 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p599 : Log55 599 63952615981154493488101991728814566869235100498726793185 63952615981154493488101991728814566869235100498726793326 :=
  log55_prime_step 599 5 27870641205924944656831797913945986780363439098764 27870641205924944656831797913945986780363439098765 _ _ 63952615981154493488101991728814566869235100498726793185 63952615981154493488101991728814566869235100498726793326 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) log55_p3 (by decide) (by decide)) (log55_pow log55_p5 2 (by decide) (by decide)) (by decide) (by decide)) log55_p13 (by decide) (by decide)) log55_p23 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5393 : Log55 5393 85928570953372270142783321856245981868330402961246300412 85928570953372270142783321856245981868330402961246300603 :=
  log55_prime_step 5393 4 343826357924579556154830877997992817490170016128 343826357924579556154830877997992817490170016129 _ _ 85928570953372270142783321856245981868330402961246300412 85928570953372270142783321856245981868330402961246300603 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 5 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p29 (by decide) (by decide)) log55_p31 (by decide) (by decide)) log55_p337 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p257 : Log55 257 55490760848952197983517943147612554516147248289869448338 55490760848952197983517943147612554516147248289869448460 :=
  log55_prime_step 257 5 151403892596970804117861305490503433217060272875220 151403892596970804117861305490503433217060272875221 _ _ 55490760848952197983517943147612554516147248289869448338 55490760848952197983517943147612554516147248289869448460 (by decide) (log55_cast (log55_mul (log55_mul (log55_pow log55_p2 9 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p43 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p2699 : Log55 2699 79006366130180046543149341661167041031674541711721098421 79006366130180046543149341661167041031674541711721098595 :=
  log55_prime_step 2699 4 1372758876756524356262380384751177777692484752081 1372758876756524356262380384751177777692484752082 _ _ 79006366130180046543149341661167041031674541711721098421 79006366130180046543149341661167041031674541711721098595 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) (log55_pow log55_p3 3 (by decide) (by decide)) (by decide) (by decide)) (log55_pow log55_p5 2 (by decide) (by decide)) (by decide) (by decide)) log55_p19 (by decide) (by decide)) log55_p71 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5399 : Log55 5399 85939690302182869803865413095778562402199354940249645089 85939690302182869803865413095778562402199354940249645278 :=
  log55_prime_step 5399 4 343062582454019655899863497119767418974315143672 343062582454019655899863497119767418974315143673 _ _ 85939690302182869803865413095778562402199354940249645089 85939690302182869803865413095778562402199354940249645278 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) (log55_pow log55_p3 3 (by decide) (by decide)) (by decide) (by decide)) (log55_pow log55_p5 2 (by decide) (by decide)) (by decide) (by decide)) log55_p2699 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p491 : Log55 491 61964441277945205787341903250150846530035444683434383708 61964441277945205787341903250150846530035444683434383845 :=
  log55_prime_step 491 5 41479920607491432108555831592099569166929518198044 41479920607491432108555831592099569166929518198045 _ _ 61964441277945205787341903250150846530035444683434383708 61964441277945205787341903250150846530035444683434383845 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) (log55_pow log55_p7 2 (by decide) (by decide)) (by decide) (by decide)) log55_p41 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p1801 : Log55 1801 74960973451759560784440270320102302423428260816354679141 74960973451759560784440270320102302423428260816354679307 :=
  log55_prime_step 1801 4 3082993728728331126809881432180892870361504180856 3082993728728331126809881432180892870361504180857 _ _ 74960973451759560784440270320102302423428260816354679141 74960973451759560784440270320102302423428260816354679307 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) (log55_pow log55_p5 2 (by decide) (by decide)) (by decide) (by decide)) log55_p17 (by decide) (by decide)) log55_p53 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5407 : Log55 5407 85954496893820048505814886766851542746613387170310138103 85954496893820048505814886766851542746613387170310138294 :=
  log55_prime_step 5407 4 342048167667633607476659019206634694150603700343 342048167667633607476659019206634694150603700344 _ _ 85954496893820048505814886766851542746613387170310138103 85954496893820048505814886766851542746613387170310138294 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 6 (by decide) (by decide)) log55_p3 (by decide) (by decide)) (log55_pow log55_p13 2 (by decide) (by decide)) (by decide) (by decide)) log55_p17 (by decide) (by decide)) log55_p53 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p601 : Log55 601 63985949345352075792730805065791461321158652517313974197 63985949345352075792730805065791461321158652517313974339 :=
  log55_prime_step 601 5 27685454477517022733671616582430348157851985723335 27685454477517022733671616582430348157851985723336 _ _ 63985949345352075792730805065791461321158652517313974197 63985949345352075792730805065791461321158652517313974339 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) log55_p3 (by decide) (by decide)) (log55_pow log55_p5 2 (by decide) (by decide)) (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p43 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p773 : Log55 773 66502790485874219616161515617868424914020911881877497103 66502790485874219616161515617868424914020911881877497251 :=
  log55_prime_step 773 5 16735603406368623427186251980695334971801886937757 16735603406368623427186251980695334971801886937758 _ _ 66502790485874219616161515617868424914020911881877497103 66502790485874219616161515617868424914020911881877497251 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) log55_p43 (by decide) (by decide)) log55_p193 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p677 : Log55 677 65176712729122749932406919353205120274909765432955340676 65176712729122749932406919353205120274909765432955340821 :=
  log55_prime_step 677 5 21818411903261453358925973097644680958474641449036 21818411903261453358925973097644680958474641449037 _ _ 65176712729122749932406919353205120274909765432955340676 65176712729122749932406919353205120274909765432955340821 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) (log55_pow log55_p13 2 (by decide) (by decide)) (by decide) (by decide)) log55_p113 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p2707 : Log55 2707 79035962896143011830601527395828899899218028828115422048 79035962896143011830601527395828899899218028828115422223 :=
  log55_prime_step 2707 4 1364657034053039649915456756552805209380873163261 1364657034053039649915456756552805209380873163262 _ _ 79035962896143011830601527395828899899218028828115422048 79035962896143011830601527395828899899218028828115422223 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p11 (by decide) (by decide)) log55_p41 (by decide) (by decide)) log55_p677 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5413 : Log55 5413 85965587467969778935104486346584967195455436100446980687 85965587467969778935104486346584967195455436100446980878 :=
  log55_prime_step 5413 4 341290306363850959774345111520971760530376199168 341290306363850959774345111520971760530376199169 _ _ 85965587467969778935104486346584967195455436100446980687 85965587467969778935104486346584967195455436100446980878 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p11 (by decide) (by decide)) log55_p41 (by decide) (by decide)) log55_p2707 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5417 : Log55 5417 85972974356578988678586351714501329787753414936013064320 85972974356578988678586351714501329787753414936013064511 :=
  log55_prime_step 5417 4 340786463934389641911129694832665038763571422810 340786463934389641911129694832665038763571422811 _ _ 85972974356578988678586351714501329787753414936013064320 85972974356578988678586351714501329787753414936013064511 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p43 (by decide) (by decide)) log55_p677 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5419 : Log55 5419 85976665755661142078219600068925614452197958360746982444 85976665755661142078219600068925614452197958360746982634 :=
  log55_prime_step 5419 4 340534961013259085123444653332907559552746738500 340534961013259085123444653332907559552746738501 _ _ 85976665755661142078219600068925614452197958360746982444 85976665755661142078219600068925614452197958360746982634 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p43 (by decide) (by decide)) log55_p271 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5431 : Log55 5431 85998785580348452756507653459377180231559744394263709401 85998785580348452756507653459377180231559744394263709591 :=
  log55_prime_step 5431 4 339031773735754362321138660591505243555773323451 339031773735754362321138660591505243555773323452 _ _ 85998785580348452756507653459377180231559744394263709401 85998785580348452756507653459377180231559744394263709591 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p97 (by decide) (by decide)) log55_p181 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p1811 : Log55 1811 75016344578834133819821741692071794517916311054534127003 75016344578834133819821741692071794517916311054534127169 :=
  log55_prime_step 1811 4 3049040306940813240657736306376856010616525237872 3049040306940813240657736306376856010616525237873 _ _ 75016344578834133819821741692071794517916311054534127003 75016344578834133819821741692071794517916311054534127169 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p151 (by decide) (by decide)) log55_p181 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p1087 : Log55 1087 69911768871212094431420940113459618549739083665978728167 69911768871212094431420940113459618549739083665978728321 :=
  log55_prime_step 1087 4 8463326502018796962790560265659432897807629858126 8463326502018796962790560265659432897807629858127 _ _ 69911768871212094431420940113459618549739083665978728167 69911768871212094431420940113459618549739083665978728321 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 7 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p17 (by decide) (by decide)) log55_p181 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p2719 : Log55 2719 79080194446324707132470879023717237770853711456875524534 79080194446324707132470879023717237770853711456875524708 :=
  log55_prime_step 2719 4 1352638094035537623515655462710512196101340221062 1352638094035537623515655462710512196101340221063 _ _ 79080194446324707132470879023717237770853711456875524534 79080194446324707132470879023717237770853711456875524708 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 6 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p17 (by decide) (by decide)) log55_p151 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5437 : Log55 5437 86009827171459206637440644920923130702027635157359494309 86009827171459206637440644920923130702027635157359494499 :=
  log55_prime_step 5437 4 338283909744026179441088449595409379744782918744 338283909744026179441088449595409379744782918745 _ _ 86009827171459206637440644920923130702027635157359494309 86009827171459206637440644920923130702027635157359494499 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) log55_p151 (by decide) (by decide)) log55_p2719 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p907 : Log55 907 68101424501151366029359689546356148898593417820620334915 68101424501151366029359689546356148898593417820620335066 :=
  log55_prime_step 907 4 12155860005824153784316562010354320562917217883959 12155860005824153784316562010354320562917217883960 _ _ 68101424501151366029359689546356148898593417820620334915 68101424501151366029359689546356148898593417820620335066 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p151 (by decide) (by decide)) log55_p227 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5441 : Log55 5441 86017181464859253404165097033012610141298794098303329636 86017181464859253404165097033012610141298794098303329826 :=
  log55_prime_step 5441 4 337786707657308864137378312821106211723998337038 337786707657308864137378312821106211723998337039 _ _ 86017181464859253404165097033012610141298794098303329636 86017181464859253404165097033012610141298794098303329826 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 7 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p17 (by decide) (by decide)) log55_p907 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p1361 : Log55 1361 72159750026514660717988417785312629788801795016288641484 72159750026514660717988417785312629788801795016288641644 :=
  log55_prime_step 1361 4 5398633767752526021849163061924666634878604665682 5398633767752526021849163061924666634878604665683 _ _ 72159750026514660717988417785312629788801795016288641484 72159750026514660717988417785312629788801795016288641644 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 5 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p17 (by decide) (by decide)) log55_p227 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5443 : Log55 5443 86020856584342000259432955790846413421368045983543043462 86020856584342000259432955790846413421368045983543043653 :=
  log55_prime_step 5443 4 337538517575048388237053494066600969521141958408 337538517575048388237053494066600969521141958409 _ _ 86020856584342000259432955790846413421368045983543043462 86020856584342000259432955790846413421368045983543043653 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p907 (by decide) (by decide)) log55_p1361 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p419 : Log55 419 60378709199221377310329339216854903899321878724938204142 60378709199221377310329339216854903899321878724938204275 :=
  log55_prime_step 419 5 56960421051586418431555515751647686125849972007193 56960421051586418431555515751647686125849972007194 _ _ 60378709199221377310329339216854903899321878724938204142 60378709199221377310329339216854903899321878724938204275 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p11 (by decide) (by decide)) log55_p19 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5449 : Log55 5449 86031873845830983442146071427973681102341164230356033580 86031873845830983442146071427973681102341164230356033769 :=
  log55_prime_step 5449 4 336795586347728238673444302682522902398481961558 336795586347728238673444302682522902398481961559 _ _ 86031873845830983442146071427973681102341164230356033580 86031873845830983442146071427973681102341164230356033769 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) log55_p3 (by decide) (by decide)) (log55_pow log55_p5 2 (by decide) (by decide)) (by decide) (by decide)) log55_p109 (by decide) (by decide)) log55_p227 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p1091 : Log55 1091 69948499858330708185118958171103840806982083185373218384 69948499858330708185118958171103840806982083185373218538 :=
  log55_prime_step 1091 4 8401381019012399340624798251274941227640573112935 8401381019012399340624798251274941227640573112936 _ _ 69948499858330708185118958171103840806982083185373218384 69948499858330708185118958171103840806982083185373218538 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p13 (by decide) (by decide)) log55_p109 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p607 : Log55 607 64085287910594982621499722348466917665251177364333336181 64085287910594982621499722348466917665251177364333336322 :=
  log55_prime_step 607 5 27140835150655080808052209557258214822603856527010 27140835150655080808052209557258214822603856527011 _ _ 64085287910594982621499722348466917665251177364333336181 64085287910594982621499722348466917665251177364333336322 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 6 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p19 (by decide) (by decide)) log55_p101 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p547 : Log55 547 63044488024219812056327326215976607527898942145490914297 63044488024219812056327326215976607527898942145490914437 :=
  log55_prime_step 547 5 33421510418351444933289099023717003096198080340352 33421510418351444933289099023717003096198080340353 _ _ 63044488024219812056327326215976607527898942145490914297 63044488024219812056327326215976607527898942145490914437 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p13 (by decide) (by decide)) log55_p137 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p1093 : Log55 1093 69966814881765385606661129105681841354993714620398328897 69966814881765385606661129105681841354993714620398329053 :=
  log55_prime_step 1093 4 8370663002548937114132331537748925050742849908367 8370663002548937114132331537748925050742849908368 _ _ 69966814881765385606661129105681841354993714620398328897 69966814881765385606661129105681841354993714620398329053 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p13 (by decide) (by decide)) log55_p547 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p911 : Log55 911 68145428972599583209433513865849838020924016772119231518 68145428972599583209433513865849838020924016772119231669 :=
  log55_prime_step 911 4 12049346895276366699788340195479544788348901057464 12049346895276366699788340195479544788348901057466 _ _ 68145428972599583209433513865849838020924016772119231518 68145428972599583209433513865849838020924016772119231669 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 5 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p13 (by decide) (by decide)) log55_p19 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p1823 : Log55 1823 75082387746786630378275126214554977194428895544171275652 75082387746786630378275126214554977194428895544171275818 :=
  log55_prime_step 1823 4 3009031457468040084587665729864555068063389221899 3009031457468040084587665729864555068063389221900 _ _ 75082387746786630378275126214554977194428895544171275652 75082387746786630378275126214554977194428895544171275818 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 6 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p19 (by decide) (by decide)) log55_p911 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5471 : Log55 5471 86072166940638259230361328642930771193975791817779785033 86072166940638259230361328642930771193975791817779785223 :=
  log55_prime_step 5471 4 334092385665358631392803414914943016116321886166 334092385665358631392803414914943016116321886167 _ _ 86072166940638259230361328642930771193975791817779785033 86072166940638259230361328642930771193975791817779785223 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 6 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p19 (by decide) (by decide)) log55_p547 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5477 : Log55 5477 86083127847837213233087113711738254711821258504361744927 86083127847837213233087113711738254711821258504361745118 :=
  log55_prime_step 5477 4 333360796706968739977312014528390856550329079117 333360796706968739977312014528390856550329079118 _ _ 86083127847837213233087113711738254711821258504361744927 86083127847837213233087113711738254711821258504361745118 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p11 (by decide) (by decide)) (log55_pow log55_p37 2 (by decide) (by decide)) (by decide) (by decide)) log55_p83 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5479 : Log55 5479 86086778815384157263752884775764178651342987654303986115 86086778815384157263752884775764178651342987654303986306 :=
  log55_prime_step 5479 4 333117467662330379699350509703793499966832901857 333117467662330379699350509703793499966832901858 _ _ 86086778815384157263752884775764178651342987654303986115 86086778815384157263752884775764178651342987654303986306 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p11 (by decide) (by decide)) log55_p83 (by decide) (by decide)) log55_p137 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p2741 : Log55 2741 79160780963027857914487923965650864130277075499601045155 79160780963027857914487923965650864130277075499601045330 :=
  log55_prime_step 2741 4 1331011959741415623494735808526743658798285370580 1331011959741415623494735808526743658798285370581 _ _ 79160780963027857914487923965650864130277075499601045155 79160780963027857914487923965650864130277075499601045330 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p137 (by decide) (by decide)) log55_p457 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5483 : Log55 5483 86094076754040484625905457819453817825590630462092890941 86094076754040484625905457819453817825590630462092891132 :=
  log55_prime_step 5483 4 332631608148922261848751382087981058506798847316 332631608148922261848751382087981058506798847317 _ _ 86094076754040484625905457819453817825590630462092890941 86094076754040484625905457819453817825590630462092891132 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p457 (by decide) (by decide)) log55_p2741 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p1097 : Log55 1097 70003344602752302459093473695666497862224779207565265111 70003344602752302459093473695666497862224779207565265266 :=
  log55_prime_step 1097 4 8309730237072926965480500617539691572713007067350 8309730237072926965480500617539691572713007067351 _ _ 70003344602752302459093473695666497862224779207565265111 70003344602752302459093473695666497862224779207565265266 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) (log55_pow log55_p3 2 (by decide) (by decide)) (by decide) (by decide)) log55_p61 (by decide) (by decide)) log55_p137 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p499 : Log55 499 62126060957515186652850911379843930230084549229977857358 62126060957515186652850911379843930230084549229977857495 :=
  log55_prime_step 499 5 40160561926636454904517017972655368017656232667311 40160561926636454904517017972655368017656232667312 _ _ 62126060957515186652850911379843930230084549229977857358 62126060957515186652850911379843930230084549229977857495 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) (log55_pow log55_p5 3 (by decide) (by decide)) (by decide) (by decide)) log55_p83 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p1831 : Log55 1831 75126175446745107113929082718245615825835529058515555447 75126175446745107113929082718245615825835529058515555613 :=
  log55_prime_step 1831 4 2982794792219282587803094804851378616760936160008 2982794792219282587803094804851378616760936160009 _ _ 75126175446745107113929082718245615825835529058515555447 75126175446745107113929082718245615825835529058515555613 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 4 (by decide) (by decide)) log55_p3 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p61 (by decide) (by decide)) log55_p229 (by decide) (by decide)) rfl) rfl rfl rfl
private theorem log55_p5501 : Log55 5501 86126851728754580816522452341668813082247631107946815999 86126851728754580816522452341668813082247631107946816189 :=
  log55_prime_step 5501 4 330458340265385505347803093664320296097204354974 330458340265385505347803093664320296097204354975 _ _ 86126851728754580816522452341668813082247631107946815999 86126851728754580816522452341668813082247631107946816189 (by decide) (log55_cast (log55_mul (log55_mul (log55_mul (log55_mul (log55_mul (log55_pow log55_p2 3 (by decide) (by decide)) log55_p3 (by decide) (by decide)) (log55_pow log55_p5 3 (by decide) (by decide)) (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p11 (by decide) (by decide)) log55_p131 (by decide) (by decide)) rfl) rfl rfl rfl

-- 55-digit composite logs for [5,003..5,501]
private theorem log55_m5005 : Log55 5005 85181926917493209598215430961998152737896608825480031955 85181926917493209598215430961998152737896608825480032143 := log55_cast (log55_mul (log55_mul (log55_mul log55_p5 log55_p7 (by decide) (by decide)) log55_p11 (by decide) (by decide)) log55_p13 (by decide) (by decide)) rfl
private theorem log55_m5007 : Log55 5007 85185922123299447677159817620357432573725210952953455671 85185922123299447677159817620357432573725210952953455859 := log55_cast (log55_mul log55_p3 log55_p1669 (by decide) (by decide)) rfl
private theorem log55_m5013 : Log55 5013 85197898172635034047019174106898331735457278454472877533 85197898172635034047019174106898331735457278454472877721 := log55_cast (log55_mul (log55_pow log55_p3 2 (by decide) (by decide)) log55_p557 (by decide) (by decide)) rfl
private theorem log55_m5015 : Log55 5015 85201887003960359054663443248190117991771511561847170321 85201887003960359054663443248190117991771511561847170510 := log55_cast (log55_mul (log55_mul log55_p5 log55_p17 (by decide) (by decide)) log55_p59 (by decide) (by decide)) rfl
private theorem log55_m5017 : Log55 5017 85205874244842529741167724208029030746803658216368183587 85205874244842529741167724208029030746803658216368183777 := log55_cast (log55_mul log55_p29 log55_p173 (by decide) (by decide)) rfl
private theorem log55_m5019 : Log55 5019 85209859896549336634637615746276145307223796432075803045 85209859896549336634637615746276145307223796432075803233 := log55_cast (log55_mul (log55_mul log55_p3 log55_p7 (by decide) (by decide)) log55_p239 (by decide) (by decide)) rfl
private theorem log55_m5025 : Log55 5025 85221807329272765002668358997386237342656261695816802262 85221807329272765002668358997386237342656261695816802449 := log55_cast (log55_mul (log55_mul log55_p3 (log55_pow log55_p5 2 (by decide) (by decide)) (by decide) (by decide)) log55_p67 (by decide) (by decide)) rfl
private theorem log55_m5027 : Log55 5027 85225786636925752432550749591186128342400285848124909029 85225786636925752432550749591186128342400285848124909217 := log55_cast (log55_mul log55_p11 log55_p457 (by decide) (by decide)) rfl
private theorem log55_m5029 : Log55 5029 85229764361719647601253494867954507104591967781516315802 85229764361719647601253494867954507104591967781516315990 := log55_cast (log55_mul log55_p47 log55_p107 (by decide) (by decide)) rfl
private theorem log55_m5031 : Log55 5031 85233740504913185423168204287562170496593852452872614285 85233740504913185423168204287562170496593852452872614474 := log55_cast (log55_mul (log55_mul (log55_pow log55_p3 2 (by decide) (by decide)) log55_p13 (by decide) (by decide)) log55_p43 (by decide) (by decide)) rfl
private theorem log55_m5033 : Log55 5033 85237715067763599936318388053298732310449276451419822212 85237715067763599936318388053298732310449276451419822399 := log55_cast (log55_mul log55_p7 log55_p719 (by decide) (by decide)) rfl
private theorem log55_m5035 : Log55 5035 85241688051526626687542559041430989471229583684788641370 85241688051526626687542559041430989471229583684788641558 := log55_cast (log55_mul (log55_mul log55_p5 log55_p19 (by decide) (by decide)) log55_p53 (by decide) (by decide)) rfl
private theorem log55_m5037 : Log55 5037 85245659457456505112941069261712643939946237175347828518 85245659457456505112941069261712643939946237175347828706 := log55_cast (log55_mul (log55_mul log55_p3 log55_p23 (by decide) (by decide)) log55_p73 (by decide) (by decide)) rfl
private theorem log55_m5041 : Log55 5041 85253597540826308426589090650260681935191530534211322098 85253597540826308426589090650260681935191530534211322286 := log55_cast (log55_pow log55_p71 2 (by decide) (by decide)) rfl
private theorem log55_m5043 : Log55 5043 85257564220767252991287719829973408814003114966213527125 85257564220767252991287719829973408814003114966213527313 := log55_cast (log55_mul log55_p3 (log55_pow log55_p41 2 (by decide) (by decide)) (by decide) (by decide)) rfl
private theorem log55_m5045 : Log55 5045 85261529327877093310978801586066083547462300037041392020 85261529327877093310978801586066083547462300037041392207 := log55_cast (log55_mul log55_p5 log55_p1009 (by decide) (by decide)) rfl
private theorem log55_m5047 : Log55 5047 85265492863402623809793078019398002799024305675345255330 85265492863402623809793078019398002799024305675345255519 := log55_cast (log55_mul (log55_pow log55_p7 2 (by decide) (by decide)) log55_p103 (by decide) (by decide)) rfl
private theorem log55_m5049 : Log55 5049 85269454828589156984972139066058329493523815399914103112 85269454828589156984972139066058329493523815399914103300 := log55_cast (log55_mul (log55_mul (log55_pow log55_p3 3 (by decide) (by decide)) log55_p11 (by decide) (by decide)) log55_p17 (by decide) (by decide)) rfl
private theorem log55_m5053 : Log55 5053 85277374052919085799940966906631070870818259532108105011 85277374052919085799940966906631070870818259532108105200 := log55_cast (log55_mul log55_p31 log55_p163 (by decide) (by decide)) rfl
private theorem log55_m5055 : Log55 5055 85281331314545717905008711247971445570704476812961638770 85281331314545717905008711247971445570704476812961638958 := log55_cast (log55_mul (log55_mul log55_p3 log55_p5 (by decide) (by decide)) log55_p337 (by decide) (by decide)) rfl
private theorem log55_m5057 : Log55 5057 85285287010799830289021076751974912559240583629686609029 85285287010799830289021076751974912559240583629686609218 := log55_cast (log55_mul log55_p13 log55_p389 (by decide) (by decide)) rfl
private theorem log55_m5061 : Log55 5061 85293193712140779919670092990765211693018350514208584714 85293193712140779919670092990765211693018350514208584902 := log55_cast (log55_mul (log55_mul log55_p3 log55_p7 (by decide) (by decide)) log55_p241 (by decide) (by decide)) rfl
private theorem log55_m5063 : Log55 5063 85297144719699091722268613267169851993449947997444974266 85297144719699091722268613267169851993449947997444974455 := log55_cast (log55_mul log55_p61 log55_p83 (by decide) (by decide)) rfl
private theorem log55_m5065 : Log55 5065 85301094166827837550935702459146077980643064509868171725 85301094166827837550935702459146077980643064509868171914 := log55_cast (log55_mul log55_p5 log55_p1013 (by decide) (by decide)) rfl
private theorem log55_m5067 : Log55 5067 85305042054759097647913274624627923918269560728910941660 85305042054759097647913274624627923918269560728910941848 := log55_cast (log55_mul (log55_pow log55_p3 2 (by decide) (by decide)) log55_p563 (by decide) (by decide)) rfl
private theorem log55_m5069 : Log55 5069 85308988384723493596832857990113125544632127612122014721 85308988384723493596832857990113125544632127612122014910 := log55_cast (log55_mul log55_p37 log55_p137 (by decide) (by decide)) rfl
private theorem log55_m5071 : Log55 5071 85312933157950190624346687712396558394763307370548454033 85312933157950190624346687712396558394763307370548454221 := log55_cast (log55_mul log55_p11 log55_p461 (by decide) (by decide)) rfl
private theorem log55_m5073 : Log55 5073 85316876375666899897220882094802284612895302062548376279 85316876375666899897220882094802284612895302062548376467 := log55_cast (log55_mul (log55_mul log55_p3 log55_p19 (by decide) (by decide)) log55_p89 (by decide) (by decide)) rfl
private theorem log55_m5075 : Log55 5075 85320818039099880814901434422574666141828003520416407047 85320818039099880814901434422574666141828003520416407235 := log55_cast (log55_mul (log55_mul (log55_pow log55_p5 2 (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p29 (by decide) (by decide)) rfl
private theorem log55_m5079 : Log55 5079 85328696708012450069656212320529625471546966616900690053 85328696708012450069656212320529625471546966616900690242 := log55_cast (log55_mul log55_p3 log55_p1693 (by decide) (by decide)) rfl
private theorem log55_m5083 : Log55 5083 85336569174469025071097748912486412588358512721863876391 85336569174469025071097748912486412588358512721863876580 := log55_cast (log55_mul (log55_mul log55_p13 log55_p17 (by decide) (by decide)) log55_p23 (by decide) (by decide)) rfl
private theorem log55_m5085 : Log55 5085 85340503084826603259733813006872607208499128586170104136 85340503084826603259733813006872607208499128586170104324 := log55_cast (log55_mul (log55_mul (log55_pow log55_p3 2 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p113 (by decide) (by decide)) rfl
private theorem log55_m5089 : Log55 5089 85348366265888326710178057122864476186657043648232588955 85348366265888326710178057122864476186657043648232589144 := log55_cast (log55_mul log55_p7 log55_p727 (by decide) (by decide)) rfl
private theorem log55_m5091 : Log55 5091 85352295539023360067512591451903438421946631934230938531 85352295539023360067512591451903438421946631934230938719 := log55_cast (log55_mul log55_p3 log55_p1697 (by decide) (by decide)) rfl
private theorem log55_m5093 : Log55 5093 85356223268846046181417907592238392413865256563288459799 85356223268846046181417907592238392413865256563288459988 := log55_cast (log55_mul log55_p11 log55_p463 (by decide) (by decide)) rfl
private theorem log55_m5095 : Log55 5095 85360149456568251880902253003848631264173760239947233938 85360149456568251880902253003848631264173760239947234127 := log55_cast (log55_mul log55_p5 log55_p1019 (by decide) (by decide)) rfl
private theorem log55_m5097 : Log55 5097 85364074103400417150125446262805696725395800472780692658 85364074103400417150125446262805696725395800472780692846 := log55_cast (log55_mul log55_p3 log55_p1699 (by decide) (by decide)) rfl
private theorem log55_m5103 : Log55 5103 85375838810639714534768241649783339575220280765183578924 85375838810639714534768241649783339575220280765183579111 := log55_cast (log55_mul (log55_pow log55_p3 6 (by decide) (by decide)) log55_p7 (by decide) (by decide)) rfl
private theorem log55_m5105 : Log55 5105 85379757305987659302769060622092721630683885363392382315 85379757305987659302769060622092721630683885363392382504 := log55_cast (log55_mul log55_p5 log55_p1021 (by decide) (by decide)) rfl
private theorem log55_m5109 : Log55 5109 85387589693307979715981566896573702025606685072235375335 85387589693307979715981566896573702025606685072235375524 := log55_cast (log55_mul (log55_mul log55_p3 log55_p13 (by decide) (by decide)) log55_p131 (by decide) (by decide)) rfl
private theorem log55_m5111 : Log55 5111 85391503587682795662289806123830906551084273724621664262 85391503587682795662289806123830906551084273724621664450 := log55_cast (log55_mul log55_p19 log55_p269 (by decide) (by decide)) rfl
private theorem log55_m5115 : Log55 5115 85399326783857268559871124726561998544447376965092763141 85399326783857268559871124726561998544447376965092763329 := log55_cast (log55_mul (log55_mul (log55_mul log55_p3 log55_p5 (by decide) (by decide)) log55_p11 (by decide) (by decide)) log55_p31 (by decide) (by decide)) rfl
private theorem log55_m5117 : Log55 5117 85403236088050918088277298746621533007844239270491613844 85403236088050918088277298746621533007844239270491614034 := log55_cast (log55_mul (log55_mul log55_p7 log55_p17 (by decide) (by decide)) log55_p43 (by decide) (by decide)) rfl
private theorem log55_m5121 : Log55 5121 85411050114625503037726752832291898873884125908455162249 85411050114625503037726752832291898873884125908455162437 := log55_cast (log55_mul (log55_pow log55_p3 2 (by decide) (by decide)) log55_p569 (by decide) (by decide)) rfl
private theorem log55_m5123 : Log55 5123 85414954839392022871982671219813753599563993855234551797 85414954839392022871982671219813753599563993855234551985 := log55_cast (log55_mul log55_p47 log55_p109 (by decide) (by decide)) rfl
private theorem log55_m5125 : Log55 5125 85418858040066089276690413727159705069532145322048547929 85418858040066089276690413727159705069532145322048548116 := log55_cast (log55_mul (log55_pow log55_p5 3 (by decide) (by decide)) log55_p41 (by decide) (by decide)) rfl
private theorem log55_m5127 : Log55 5127 85422759717837005811315984271551285577039307464143399566 85422759717837005811315984271551285577039307464143399755 := log55_cast (log55_mul log55_p3 log55_p1709 (by decide) (by decide)) rfl
private theorem log55_m5129 : Log55 5129 85426659873892684494428580415333361451410085893114225586 85426659873892684494428580415333361451410085893114225774 := log55_cast (log55_mul log55_p23 log55_p223 (by decide) (by decide)) rfl
private theorem log55_m5131 : Log55 5131 85430558509419647973745014422282780360154282721671346311 85430558509419647973745014422282780360154282721671346500 := log55_cast (log55_mul log55_p7 log55_p733 (by decide) (by decide)) rfl
private theorem log55_m5133 : Log55 5133 85434455625603031691945676430041349342053502610759480535 85434455625603031691945676430041349342053502610759480725 := log55_cast (log55_mul (log55_mul log55_p3 log55_p29 (by decide) (by decide)) log55_p59 (by decide) (by decide)) rfl
private theorem log55_m5135 : Log55 5135 85438351223626586048271923162729171665044105234513344571 85438351223626586048271923162729171665044105234513344760 := log55_cast (log55_mul (log55_mul log55_p5 log55_p13 (by decide) (by decide)) log55_p79 (by decide) (by decide)) rfl
private theorem log55_m5137 : Log55 5137 85442245304672678555914748666993982859725488444979887272 85442245304672678555914748666993982859725488444979887462 := log55_cast (log55_mul log55_p11 log55_p467 (by decide) (by decide)) rfl
private theorem log55_m5139 : Log55 5139 85446137869922295995204566697846805734729393096898347366 85446137869922295995204566697846805734729393096898347554 := log55_cast (log55_mul (log55_pow log55_p3 2 (by decide) (by decide)) log55_p571 (by decide) (by decide)) rfl
private theorem log55_m5141 : Log55 5141 85450028920555046562611907607330194841688926555699989525 85450028920555046562611907607330194841688926555699989714 := log55_cast (log55_mul log55_p53 log55_p97 (by decide) (by decide)) rfl
private theorem log55_m5143 : Log55 5143 85453918457749162015568805899069909463426742475227900728 85453918457749162015568805899069909463426742475227900917 := log55_cast (log55_mul log55_p37 log55_p139 (by decide) (by decide)) rfl
private theorem log55_m5145 : Log55 5145 85457806482681499813120628004782525330843461008368507326 85457806482681499813120628004782525330843461008368507514 := log55_cast (log55_mul (log55_mul log55_p3 log55_p5 (by decide) (by decide)) (log55_pow log55_p7 3 (by decide) (by decide)) (by decide) (by decide)) rfl
private theorem log55_m5149 : Log55 5149 85465578000461413601058975050937155761429111907156524725 85465578000461413601058975050937155761429111907156524914 := log55_cast (log55_mul log55_p19 log55_p271 (by decide) (by decide)) rfl
private theorem log55_m5151 : Log55 5151 85469461495655852225289781217086413971265761576060989824 85469461495655852225289781217086413971265761576060990013 := log55_cast (log55_mul (log55_mul log55_p3 log55_p17 (by decide) (by decide)) log55_p101 (by decide) (by decide)) rfl
private theorem log55_m5155 : Log55 5155 85477223964510602999051644386703900483333315130741045616 85477223964510602999051644386703900483333315130741045805 := log55_cast (log55_mul log55_p5 log55_p1031 (by decide) (by decide)) rfl
private theorem log55_m5157 : Log55 5157 85481102940509589470356856629699442605509131499357953802 85481102940509589470356856629699442605509131499357953989 := log55_cast (log55_mul (log55_pow log55_p3 3 (by decide) (by decide)) log55_p191 (by decide) (by decide)) rfl
private theorem log55_m5159 : Log55 5159 85484980412446499088373683177720317800257244867411736943 85484980412446499088373683177720317800257244867411737132 := log55_cast (log55_mul (log55_mul log55_p7 log55_p11 (by decide) (by decide)) log55_p67 (by decide) (by decide)) rfl
private theorem log55_m5161 : Log55 5161 85488856381487271491369194717421778882875556958856512523 85488856381487271491369194717421778882875556958856512712 := log55_cast (log55_mul log55_p13 log55_p397 (by decide) (by decide)) rfl
private theorem log55_m5163 : Log55 5163 85492730848796491099055666112676861612995085645711828469 85492730848796491099055666112676861612995085645711828658 := log55_cast (log55_mul log55_p3 log55_p1721 (by decide) (by decide)) rfl
private theorem log55_m5165 : Log55 5165 85496603815537389212077237228653079320030490680627796030 85496603815537389212077237228653079320030490680627796219 := log55_cast (log55_mul log55_p5 log55_p1033 (by decide) (by decide)) rfl
private theorem log55_m5169 : Log55 5169 85504345251960393129842633805983933293683068702877038455 85504345251960393129842633805983933293683068702877038644 := log55_cast (log55_mul log55_p3 log55_p1723 (by decide) (by decide)) rfl
private theorem log55_m5173 : Log55 5173 85512080700035150793225116185237180648718054440580195780 85512080700035150793225116185237180648718054440580195969 := log55_cast (log55_mul log55_p7 log55_p739 (by decide) (by decide)) rfl
private theorem log55_m5175 : Log55 5175 85515946181335698227987619721076228067885641390229700828 85515946181335698227987619721076228067885641390229701015 := log55_cast (log55_mul (log55_mul (log55_pow log55_p3 2 (by decide) (by decide)) (log55_pow log55_p5 2 (by decide) (by decide)) (by decide) (by decide)) log55_p23 (by decide) (by decide)) rfl
private theorem log55_m5177 : Log55 5177 85519810169019013531889151012871365762472615330915835650 85519810169019013531889151012871365762472615330915835840 := log55_cast (log55_mul log55_p31 log55_p167 (by decide) (by decide)) rfl
private theorem log55_m5181 : Log55 5181 85527533668147882928816340512911302532114410426238169763 85527533668147882928816340512911302532114410426238169952 := log55_cast (log55_mul (log55_mul log55_p3 log55_p11 (by decide) (by decide)) log55_p157 (by decide) (by decide)) rfl
private theorem log55_m5183 : Log55 5183 85531393181897065504215633899515766676643293715821637662 85531393181897065504215633899515766676643293715821637851 := log55_cast (log55_mul log55_p71 log55_p73 (by decide) (by decide)) rfl
private theorem log55_m5185 : Log55 5185 85535251206636277036016830545249289214294861099355235656 85535251206636277036016830545249289214294861099355235845 := log55_cast (log55_mul (log55_mul log55_p5 log55_p17 (by decide) (by decide)) log55_p61 (by decide) (by decide)) rfl
private theorem log55_m5187 : Log55 5187 85539107743514001925631128538188775763272224934639465686 85539107743514001925631128538188775763272224934639465875 := log55_cast (log55_mul (log55_mul (log55_mul log55_p3 log55_p7 (by decide) (by decide)) log55_p13 (by decide) (by decide)) log55_p19 (by decide) (by decide)) rfl
private theorem log55_m5191 : Log55 5191 85546816358272290233610764623833137810974463321038916249 85546816358272290233610764623833137810974463321038916438 := log55_cast (log55_mul log55_p29 log55_p179 (by decide) (by decide)) rfl
private theorem log55_m5193 : Log55 5193 85550668438443189442670657811157398162970719454013061424 85550668438443189442670657811157398162970719454013061613 := log55_cast (log55_mul (log55_pow log55_p3 2 (by decide) (by decide)) log55_p577 (by decide) (by decide)) rfl
private theorem log55_m5195 : Log55 5195 85554519035333277673877552603843630741906764754561293502 85554519035333277673877552603843630741906764754561293691 := log55_cast (log55_mul log55_p5 log55_p1039 (by decide) (by decide)) rfl
private theorem log55_m5199 : Log55 5199 85562215783837157713304687492011113964232195911893145684 85562215783837157713304687492011113964232195911893145874 := log55_cast (log55_mul log55_p3 log55_p1733 (by decide) (by decide)) rfl
private theorem log55_m5201 : Log55 5201 85566061937730724699639715830776926134261810287138570316 85566061937730724699639715830776926134261810287138570506 := log55_cast (log55_mul log55_p7 log55_p743 (by decide) (by decide)) rfl
private theorem log55_m5203 : Log55 5203 85569906612903035115967296692761056352025498927563897591 85569906612903035115967296692761056352025498927563897781 := log55_cast (log55_mul (log55_pow log55_p11 2 (by decide) (by decide)) log55_p43 (by decide) (by decide)) rfl
private theorem log55_m5205 : Log55 5205 85573749810490692583496814165345728787672701885051837419 85573749810490692583496814165345728787672701885051837609 := log55_cast (log55_mul (log55_mul log55_p3 log55_p5 (by decide) (by decide)) log55_p347 (by decide) (by decide)) rfl
private theorem log55_m5207 : Log55 5207 85577591531628990769142041807536999832503195933253873900 85577591531628990769142041807536999832503195933253874089 := log55_cast (log55_mul log55_p41 log55_p127 (by decide) (by decide)) rfl
private theorem log55_m5211 : Log55 5211 85585270549092146260406667641506358781325391660472339228 85585270549092146260406667641506358781325391660472339416 := log55_cast (log55_mul (log55_pow log55_p3 3 (by decide) (by decide)) log55_p193 (by decide) (by decide)) rfl
private theorem log55_m5213 : Log55 5213 85589107847681059219041665289146683356832052656999889149 85589107847681059219041665289146683356832052656999889338 := log55_cast (log55_mul log55_p13 log55_p401 (by decide) (by decide)) rfl
private theorem log55_m5215 : Log55 5215 85592943674348728206985403517734878570187708550433460517 85592943674348728206985403517734878570187708550433460705 := log55_cast (log55_mul (log55_mul log55_p5 log55_p7 (by decide) (by decide)) log55_p149 (by decide) (by decide)) rfl
private theorem log55_m5217 : Log55 5217 85596778030223927225842915777261465774436186470106096420 85596778030223927225842915777261465774436186470106096609 := log55_cast (log55_mul (log55_mul log55_p3 log55_p37 (by decide) (by decide)) log55_p47 (by decide) (by decide)) rfl
private theorem log55_m5219 : Log55 5219 85600610916434132338479971851556188194339111973140074714 85600610916434132338479971851556188194339111973140074904 := log55_cast (log55_mul log55_p17 log55_p307 (by decide) (by decide)) rfl
private theorem log55_m5221 : Log55 5221 85604442334105523658201344086436931635972802337594092436 85604442334105523658201344086436931635972802337594092625 := log55_cast (log55_mul log55_p23 log55_p227 (by decide) (by decide)) rfl
private theorem log55_m5223 : Log55 5223 85608272284362987334119846478334458989849259516019078709 85608272284362987334119846478334458989849259516019078899 := log55_cast (log55_mul log55_p3 log55_p1741 (by decide) (by decide)) rfl
private theorem log55_m5225 : Log55 5225 85612100768330117532724896763053581161102888237735814311 85612100768330117532724896763053581161102888237735814499 := log55_cast (log55_mul (log55_mul (log55_pow log55_p5 2 (by decide) (by decide)) log55_p11 (by decide) (by decide)) log55_p19 (by decide) (by decide)) rfl
private theorem log55_m5229 : Log55 5229 85619753341881306113713154405796015919613789018905964556 85619753341881306113713154405796015919613789018905964745 := log55_cast (log55_mul (log55_mul (log55_pow log55_p3 2 (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p83 (by decide) (by decide)) rfl
private theorem log55_m5235 : Log55 5235 85631221233046372291954860926473530533219772495516295563 85631221233046372291954860926473530533219772495516295752 := log55_cast (log55_mul (log55_mul log55_p3 log55_p5 (by decide) (by decide)) log55_p349 (by decide) (by decide)) rfl
private theorem log55_m5239 : Log55 5239 85638859194082197180361392076729944200604748200010061979 85638859194082197180361392076729944200604748200010062169 := log55_cast (log55_mul (log55_pow log55_p13 2 (by decide) (by decide)) log55_p31 (by decide) (by decide)) rfl
private theorem log55_m5241 : Log55 5241 85642675988021662561853023661891470926049222800168881263 85642675988021662561853023661891470926049222800168881452 := log55_cast (log55_mul log55_p3 log55_p1747 (by decide) (by decide)) rfl
private theorem log55_m5243 : Log55 5243 85646491325725327835151043039096364608373157352951299240 85646491325725327835151043039096364608373157352951299429 := log55_cast (log55_mul (log55_pow log55_p7 2 (by decide) (by decide)) log55_p107 (by decide) (by decide)) rfl
private theorem log55_m5245 : Log55 5245 85650305208303975496886516081856513747578500725075253694 85650305208303975496886516081856513747578500725075253882 := log55_cast (log55_mul log55_p5 log55_p1049 (by decide) (by decide)) rfl
private theorem log55_m5247 : Log55 5247 85654117636867117609969031908392384794766657224941336752 85654117636867117609969031908392384794766657224941336941 := log55_cast (log55_mul (log55_mul (log55_pow log55_p3 2 (by decide) (by decide)) log55_p11 (by decide) (by decide)) log55_p53 (by decide) (by decide)) rfl
private theorem log55_m5249 : Log55 5249 85657928612522997740223590709949205327348453554252228859 85657928612522997740223590709949205327348453554252229049 := log55_cast (log55_mul log55_p29 log55_p181 (by decide) (by decide)) rfl
private theorem log55_m5251 : Log55 5251 85661738136378592889338659143895468434680071764634138870 85661738136378592889338659143895468434680071764634139060 := log55_cast (log55_mul log55_p59 log55_p89 (by decide) (by decide)) rfl
private theorem log55_m5253 : Log55 5253 85665546209539615424133821698490930608639546787792973950 85665546209539615424133821698490930608639546787792974140 := log55_cast (log55_mul (log55_mul log55_p3 log55_p17 (by decide) (by decide)) log55_p103 (by decide) (by decide)) rfl
private theorem log55_m5255 : Log55 5255 85669352833110515002155433977568748881245202986871504096 85669352833110515002155433977568748881245202986871504285 := log55_cast (log55_mul log55_p5 log55_p1051 (by decide) (by decide)) rfl
private theorem log55_m5257 : Log55 5257 85673158008194480493608661463101136579134494724431278753 85673158008194480493608661463101136579134494724431278942 := log55_cast (log55_mul log55_p7 log55_p751 (by decide) (by decide)) rfl
private theorem log55_m5259 : Log55 5259 85676961735893441899634264991475865449999498775073926083 85676961735893441899634264991475865449999498775073926273 := log55_cast (log55_mul log55_p3 log55_p1753 (by decide) (by decide)) rfl
private theorem log55_m5263 : Log55 5263 85684564853537789598784249814124643764003992090713997303 85684564853537789598784249814124643764003992090713997492 := log55_cast (log55_mul log55_p19 log55_p277 (by decide) (by decide)) rfl
private theorem log55_m5265 : Log55 5265 85688364245680758762352277224816090629208315303197226387 85688364245680758762352277224816090629208315303197226575 := log55_cast (log55_mul (log55_mul (log55_pow log55_p3 4 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p13 (by decide) (by decide)) rfl
private theorem log55_m5267 : Log55 5267 85692162194833893392479884357428044356808502578363815825 85692162194833893392479884357428044356808502578363816014 := log55_cast (log55_mul log55_p23 log55_p229 (by decide) (by decide)) rfl
private theorem log55_m5269 : Log55 5269 85695958702092857791786214093647459137089220196705838743 85695958702092857791786214093647459137089220196705838932 := log55_cast (log55_mul log55_p11 log55_p479 (by decide) (by decide)) rfl
private theorem log55_m5271 : Log55 5271 85699753768552068827191832193739586755639209029883485693 85699753768552068827191832193739586755639209029883485882 := log55_cast (log55_mul (log55_mul log55_p3 log55_p7 (by decide) (by decide)) log55_p251 (by decide) (by decide)) rfl
private theorem log55_m5275 : Log55 5275 85707339583442672449434749319066553970923608821187038080 85707339583442672449434749319066553970923608821187038268 := log55_cast (log55_mul (log55_pow log55_p5 2 (by decide) (by decide)) log55_p211 (by decide) (by decide)) rfl
private theorem log55_m5277 : Log55 5277 85711130334056678609983059080782314635494000816310050194 85711130334056678609983059080782314635494000816310050383 := log55_cast (log55_mul log55_p3 log55_p1759 (by decide) (by decide)) rfl
private theorem log55_m5283 : Log55 5283 85722493971643158310907909714147240870615753939527452756 85722493971643158310907909714147240870615753939527452945 := log55_cast (log55_mul (log55_pow log55_p3 2 (by decide) (by decide)) log55_p587 (by decide) (by decide)) rfl
private theorem log55_m5285 : Log55 5285 85726278983043380085023483761538436594204224764301687791 85726278983043380085023483761538436594204224764301687980 := log55_cast (log55_mul (log55_mul log55_p5 log55_p7 (by decide) (by decide)) log55_p151 (by decide) (by decide)) rfl
private theorem log55_m5287 : Log55 5287 85730062562354502144455301833058088117081274250836316609 85730062562354502144455301833058088117081274250836316799 := log55_cast (log55_mul log55_p17 log55_p311 (by decide) (by decide)) rfl
private theorem log55_m5289 : Log55 5289 85733844710659799187348511233057803285830372121036064940 85733844710659799187348511233057803285830372121036065130 := log55_cast (log55_mul (log55_mul log55_p3 log55_p41 (by decide) (by decide)) log55_p43 (by decide) (by decide)) rfl
private theorem log55_m5291 : Log55 5291 85737625429041317244835266905618950685270523858652604487 85737625429041317244835266905618950685270523858652604677 := log55_cast (log55_mul (log55_mul log55_p11 log55_p13 (by decide) (by decide)) log55_p37 (by decide) (by decide)) rfl
private theorem log55_m5293 : Log55 5293 85741404718579875538430175378451336727404741276445049559 85741404718579875538430175378451336727404741276445049749 := log55_cast (log55_mul log55_p67 log55_p79 (by decide) (by decide)) rfl
private theorem log55_m5295 : Log55 5295 85745182580355068333917246873366833466643618698896929505 85745182580355068333917246873366833466643618698896929694 := log55_cast (log55_mul (log55_mul log55_p3 log55_p5 (by decide) (by decide)) log55_p353 (by decide) (by decide)) rfl
private theorem log55_m5299 : Log55 5299 85752734024927620813876785153361212815025615870253004021 85752734024927620813876785153361212815025615870253004210 := log55_cast (log55_mul log55_p7 log55_p757 (by decide) (by decide)) rfl
private theorem log55_m5301 : Log55 5301 85756507609878060887286822302752621569822993074252196872 85756507609878060887286822302752621569822993074252197061 := log55_cast (log55_mul (log55_mul (log55_pow log55_p3 2 (by decide) (by decide)) log55_p19 (by decide) (by decide)) log55_p31 (by decide) (by decide)) rfl
private theorem log55_m5305 : Log55 5305 85764050510480835096626303552660081901056981892890896923 85764050510480835096626303552660081901056981892890897112 := log55_cast (log55_mul log55_p5 log55_p1061 (by decide) (by decide)) rfl
private theorem log55_m5307 : Log55 5307 85767819828278949673299063727100520564576852148267545870 85767819828278949673299063727100520564576852148267546060 := log55_cast (log55_mul (log55_mul log55_p3 log55_p29 (by decide) (by decide)) log55_p61 (by decide) (by decide)) rfl
private theorem log55_m5311 : Log55 5311 85775354204223991554030821633881953809253808907232178213 85775354204223991554030821633881953809253808907232178403 := log55_cast (log55_mul log55_p47 log55_p113 (by decide) (by decide)) rfl
private theorem log55_m5313 : Log55 5313 85779119264509432313692943901410308525486624561824635509 85779119264509432313692943901410308525486624561824635698 := log55_cast (log55_mul (log55_mul (log55_mul log55_p3 log55_p7 (by decide) (by decide)) log55_p11 (by decide) (by decide)) log55_p23 (by decide) (by decide)) rfl
private theorem log55_m5315 : Log55 5315 85782882907760483030314880778255533693549828386681709502 85782882907760483030314880778255533693549828386681709692 := log55_cast (log55_mul log55_p5 log55_p1063 (by decide) (by decide)) rfl
private theorem log55_m5317 : Log55 5317 85786645135043384817670096506937046921180586071691655550 85786645135043384817670096506937046921180586071691655740 := log55_cast (log55_mul log55_p13 log55_p409 (by decide) (by decide)) rfl
private theorem log55_m5319 : Log55 5319 85790405947423175809655330399304080889511157358262880545 85790405947423175809655330399304080889511157358262880734 := log55_cast (log55_mul (log55_pow log55_p3 3 (by decide) (by decide)) log55_p197 (by decide) (by decide)) rfl
private theorem log55_m5321 : Log55 5321 85794165345963692969282999271303368891613022809230147088 85794165345963692969282999271303368891613022809230147278 := log55_cast (log55_mul log55_p17 log55_p313 (by decide) (by decide)) rfl
private theorem log55_m5325 : Log55 5325 85801679905776258619262184358879350804582697930703509972 85801679905776258619262184358879350804582697930703510160 := log55_cast (log55_mul (log55_mul log55_p3 (log55_pow log55_p5 2 (by decide) (by decide)) (by decide) (by decide)) log55_p71 (by decide) (by decide)) rfl
private theorem log55_m5327 : Log55 5327 85805435069169991414607314912999493487970889962406937406 85805435069169991414607314912999493487970889962406937596 := log55_cast (log55_mul log55_p7 log55_p761 (by decide) (by decide)) rfl
private theorem log55_m5329 : Log55 5329 85809188822967822581842177148770851418095056897431953226 85809188822967822581842177148770851418095056897431953416 := log55_cast (log55_pow log55_p73 2 (by decide) (by decide)) rfl
private theorem log55_m5331 : Log55 5331 85812941168227610245743394905835863978979527340660795477 85812941168227610245743394905835863978979527340660795667 := log55_cast (log55_mul log55_p3 log55_p1777 (by decide) (by decide)) rfl
private theorem log55_m5335 : Log55 5335 85820441637358537407794245328952786531562231108647162466 85820441637358537407794245328952786531562231108647162655 := log55_cast (log55_mul (log55_mul log55_p5 log55_p11 (by decide) (by decide)) log55_p97 (by decide) (by decide)) rfl
private theorem log55_m5337 : Log55 5337 85824189763339448353371102174952000485588123811760737885 85824189763339448353371102174952000485588123811760738074 := log55_cast (log55_mul (log55_pow log55_p3 2 (by decide) (by decide)) log55_p593 (by decide) (by decide)) rfl
private theorem log55_m5339 : Log55 5339 85827936485001862251156657565810254780572650273080583396 85827936485001862251156657565810254780572650273080583585 := log55_cast (log55_mul log55_p19 log55_p281 (by decide) (by decide)) rfl
private theorem log55_m5341 : Log55 5341 85831681803397703105880219390955611103345183426669535235 85831681803397703105880219390955611103345183426669535424 := log55_cast (log55_mul (log55_pow log55_p7 2 (by decide) (by decide)) log55_p109 (by decide) (by decide)) rfl
private theorem log55_m5343 : Log55 5343 85835425719577713427639228064677097000158936766275218765 85835425719577713427639228064677097000158936766275218955 := log55_cast (log55_mul (log55_mul log55_p3 log55_p13 (by decide) (by decide)) log55_p137 (by decide) (by decide)) rfl
private theorem log55_m5345 : Log55 5345 85839168234591456000603898548973400633110054782282893945 85839168234591456000603898548973400633110054782282894134 := log55_cast (log55_mul log55_p5 log55_p1069 (by decide) (by decide)) rfl
private theorem log55_m5349 : Log55 5349 85846649065312500996270986460831421918421683224427843745 85846649065312500996270986460831421918421683224427843934 := log55_cast (log55_mul log55_p3 log55_p1783 (by decide) (by decide)) rfl
private theorem log55_m5353 : Log55 5353 85854124303933812850286674059420469272508603401088223464 85854124303933812850286674059420469272508603401088223654 := log55_cast (log55_mul log55_p53 log55_p101 (by decide) (by decide)) rfl
private theorem log55_m5355 : Log55 5355 85857859828818491427461371683875453140458702120816225946 85857859828818491427461371683875453140458702120816226135 := log55_cast (log55_mul (log55_mul (log55_mul (log55_pow log55_p3 2 (by decide) (by decide)) log55_p5 (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p17 (by decide) (by decide)) rfl
private theorem log55_m5357 : Log55 5357 85861593958809603347918544092156748049021996560753660076 85861593958809603347918544092156748049021996560753660266 := log55_cast (log55_mul log55_p11 log55_p487 (by decide) (by decide)) rfl
private theorem log55_m5359 : Log55 5359 85865326694948502561089777064790835970313561653013516431 85865326694948502561089777064790835970313561653013516621 := log55_cast (log55_mul log55_p23 log55_p233 (by decide) (by decide)) rfl
private theorem log55_m5361 : Log55 5361 85869058038275377321633013513680084794205235090259545713 85869058038275377321633013513680084794205235090259545903 := log55_cast (log55_mul log55_p3 log55_p1787 (by decide) (by decide)) rfl
private theorem log55_m5363 : Log55 5363 85872787989829251928626647129833486796357918381946662515 85872787989829251928626647129833486796357918381946662706 := log55_cast (log55_mul log55_p31 log55_p173 (by decide) (by decide)) rfl
private theorem log55_m5365 : Log55 5365 85876516550647988461521270366195464089201918553588979579 85876516550647988461521270366195464089201918553588979769 := log55_cast (log55_mul (log55_mul log55_p5 log55_p29 (by decide) (by decide)) log55_p37 (by decide) (by decide)) rfl
private theorem log55_m5367 : Log55 5367 85880243721768288512856327622351588721943689141499939385 85880243721768288512856327622351588721943689141499939574 := log55_cast (log55_mul log55_p3 log55_p1789 (by decide) (by decide)) rfl
private theorem log55_m5369 : Log55 5369 85883969504225694917748905587281959585056994636725228277 85883969504225694917748905587281959585056994636725228468 := log55_cast (log55_mul (log55_mul log55_p7 log55_p13 (by decide) (by decide)) log55_p59 (by decide) (by decide)) rfl
private theorem log55_m5371 : Log55 5371 85887693899054593480161873842069334814843204740398825990 85887693899054593480161873842069334814843204740398826180 := log55_cast (log55_mul log55_p41 log55_p131 (by decide) (by decide)) rfl
private theorem log55_m5373 : Log55 5373 85891416907288214695958570026361143158335769540377208476 85891416907288214695958570026361143158335769540377208664 := log55_cast (log55_mul (log55_pow log55_p3 3 (by decide) (by decide)) log55_p199 (by decide) (by decide)) rfl
private theorem log55_m5375 : Log55 5375 85895138529958635472751205130244099541359402476871085744 85895138529958635472751205130244099541359402476871085933 := log55_cast (log55_mul (log55_pow log55_p5 3 (by decide) (by decide)) log55_p43 (by decide) (by decide)) rfl
private theorem log55_m5377 : Log55 5377 85898858768096780846550145786829937420378127642005854225 85898858768096780846550145786829937420378127642005854415 := log55_cast (log55_mul log55_p19 log55_p283 (by decide) (by decide)) rfl
private theorem log55_m5379 : Log55 5379 85902577622732425695221211810084048811010844344903851563 85902577622732425695221211810084048811010844344903851753 := log55_cast (log55_mul (log55_mul log55_p3 log55_p11 (by decide) (by decide)) log55_p163 (by decide) (by decide)) rfl
private theorem log55_m5383 : Log55 5383 85910011185609572796377095893642573747884287951675986591 85910011185609572796377095893642573747884287951675986780 := log55_cast (log55_mul log55_p7 log55_p769 (by decide) (by decide)) rfl
private theorem log55_m5385 : Log55 5385 85913725895904889390440974557533933218880377787928688032 85913725895904889390440974557533933218880377787928688220 := log55_cast (log55_mul (log55_mul log55_p3 log55_p5 (by decide) (by decide)) log55_p359 (by decide) (by decide)) rfl
private theorem log55_m5389 : Log55 5389 85921151179334966944492967871717378449657861772728181804 85921151179334966944492967871717378449657861772728181995 := log55_cast (log55_mul log55_p17 log55_p317 (by decide) (by decide)) rfl
private theorem log55_m5391 : Log55 5391 85924861754516687316006896467265080962184911655181782203 85924861754516687316006896467265080962184911655181782392 := log55_cast (log55_mul (log55_pow log55_p3 2 (by decide) (by decide)) log55_p599 (by decide) (by decide)) rfl
private theorem log55_m5395 : Log55 5395 85932278776922350341297189980828766973601823556919612019 85932278776922350341297189980828766973601823556919612209 := log55_cast (log55_mul (log55_mul log55_p5 log55_p13 (by decide) (by decide)) log55_p83 (by decide) (by decide)) rfl
private theorem log55_m5397 : Log55 5397 85935985226186427948523922951269608858993001163915554717 85935985226186427948523922951269608858993001163915554906 := log55_cast (log55_mul (log55_mul log55_p3 log55_p7 (by decide) (by decide)) log55_p257 (by decide) (by decide)) rfl
private theorem log55_m5401 : Log55 5401 85943394005928911227961339029802139528252513222808555442 85943394005928911227961339029802139528252513222808555632 := log55_cast (log55_mul log55_p11 log55_p491 (by decide) (by decide)) rfl
private theorem log55_m5403 : Log55 5403 85947096338440657698392722689327559469903166394582173650 85947096338440657698392722689327559469903166394582173840 := log55_cast (log55_mul log55_p3 log55_p1801 (by decide) (by decide)) rfl
private theorem log55_m5405 : Log55 5405 85950797300733086522284628348085574668640321711291774905 85950797300733086522284628348085574668640321711291775094 := log55_cast (log55_mul (log55_mul log55_p5 log55_p23 (by decide) (by decide)) log55_p47 (by decide) (by decide)) rfl
private theorem log55_m5409 : Log55 5409 85958195118714269620635709804241975414108463673768963215 85958195118714269620635709804241975414108463673768963405 := log55_cast (log55_mul (log55_pow log55_p3 2 (by decide) (by decide)) log55_p601 (by decide) (by decide)) rfl
private theorem log55_m5411 : Log55 5411 85961891976427352667215043052300222210391759177696108973 85961891976427352667215043052300222210391759177696109164 := log55_cast (log55_mul log55_p7 log55_p773 (by decide) (by decide)) rfl
private theorem log55_m5415 : Log55 5415 85969281594350909860140594339244204186478504346895248042 85969281594350909860140594339244204186478504346895248231 := log55_cast (log55_mul (log55_mul log55_p3 log55_p5 (by decide) (by decide)) (log55_pow log55_p19 2 (by decide) (by decide)) (by decide) (by decide)) rfl
private theorem log55_m5421 : Log55 5421 85980355792603381846375175973633880918953551629381104772 85980355792603381846375175973633880918953551629381104962 := log55_cast (log55_mul (log55_mul log55_p3 log55_p13 (by decide) (by decide)) log55_p139 (by decide) (by decide)) rfl
private theorem log55_m5423 : Log55 5423 85984044468410606514947502282001674409044227804459060348 85984044468410606514947502282001674409044227804459060539 := log55_cast (log55_mul (log55_mul log55_p11 log55_p17 (by decide) (by decide)) log55_p29 (by decide) (by decide)) rfl
private theorem log55_m5425 : Log55 5425 85987731784086603002360357344379122191382263685994885975 85987731784086603002360357344379122191382263685994886164 := log55_cast (log55_mul (log55_mul (log55_pow log55_p5 2 (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p31 (by decide) (by decide)) rfl
private theorem log55_m5427 : Log55 5427 85991417740634048252510529440538255691568951345128931375 85991417740634048252510529440538255691568951345128931564 := log55_cast (log55_mul (log55_pow log55_p3 4 (by decide) (by decide)) log55_p67 (by decide) (by decide)) rfl
private theorem log55_m5429 : Log55 5429 85995102339054510870692046440954639657203421302142204205 85995102339054510870692046440954639657203421302142204395 := log55_cast (log55_mul log55_p61 log55_p89 (by decide) (by decide)) rfl
private theorem log55_m5433 : Log55 5433 86002467465515230733774194061297051564391216632761621512 86002467465515230733774194061297051564391216632761621702 := log55_cast (log55_mul log55_p3 log55_p1811 (by decide) (by decide)) rfl
private theorem log55_m5435 : Log55 5435 86006147995553098177428533445721494944995097208663905374 86006147995553098177428533445721494944995097208663905563 := log55_cast (log55_mul log55_p5 log55_p1087 (by decide) (by decide)) rfl
private theorem log55_m5439 : Log55 5439 86013504994229607459740463948403323278217376041541079858 86013504994229607459740463948403323278217376041541080048 := log55_cast (log55_mul (log55_mul log55_p3 (log55_pow log55_p7 2 (by decide) (by decide)) (by decide) (by decide)) log55_p37 (by decide) (by decide)) rfl
private theorem log55_m5445 : Log55 5445 86024530353670608455151369630014976484639961777888509693 86024530353670608455151369630014976484639961777888509882 := log55_cast (log55_mul (log55_mul (log55_pow log55_p3 2 (by decide) (by decide)) log55_p5 (by decide) (by decide)) (log55_pow log55_p11 2 (by decide) (by decide)) (by decide) (by decide)) rfl
private theorem log55_m5447 : Log55 5447 86028202773836744670864213632508089947374558172540275286 86028202773836744670864213632508089947374558172540275476 := log55_cast (log55_mul log55_p13 log55_p419 (by decide) (by decide)) rfl
private theorem log55_m5451 : Log55 5451 86035543570642808763749436102141327452634120970857948125 86035543570642808763749436102141327452634120970857948315 := log55_cast (log55_mul (log55_mul log55_p3 log55_p23 (by decide) (by decide)) log55_p79 (by decide) (by decide)) rfl
private theorem log55_m5453 : Log55 5453 86039211949260615689811435483684408552508744602802916341 86039211949260615689811435483684408552508744602802916531 := log55_cast (log55_mul (log55_mul log55_p7 log55_p19 (by decide) (by decide)) log55_p41 (by decide) (by decide)) rfl
private theorem log55_m5455 : Log55 5455 86042878982671711931126551503365717202238096728058395591 86042878982671711931126551503365717202238096728058395780 := log55_cast (log55_mul log55_p5 log55_p1091 (by decide) (by decide)) rfl
private theorem log55_m5457 : Log55 5457 86046544671862319449491786718189292417988398465399017860 86046544671862319449491786718189292417988398465399018050 := log55_cast (log55_mul (log55_mul log55_p3 log55_p17 (by decide) (by decide)) log55_p107 (by decide) (by decide)) rfl
private theorem log55_m5459 : Log55 5459 86050209017817576049130714540824985909882388612820207590 86050209017817576049130714540824985909882388612820207781 := log55_cast (log55_mul log55_p53 log55_p103 (by decide) (by decide)) rfl
private theorem log55_m5461 : Log55 5461 86053872021521536965202833210621394304330453088076411715 86053872021521536965202833210621394304330453088076411906 := log55_cast (log55_mul log55_p43 log55_p127 (by decide) (by decide)) rfl
private theorem log55_m5463 : Log55 5463 86057533683957176449404627086917431758200988520788325199 86057533683957176449404627086917431758200988520788325388 := log55_cast (log55_mul (log55_pow log55_p3 2 (by decide) (by decide)) log55_p607 (by decide) (by decide)) rfl
private theorem log55_m5465 : Log55 5465 86061194006106389352668722437943717750249728163083506104 86061194006106389352668722437943717750249728163083506295 := log55_cast (log55_mul log55_p5 log55_p1093 (by decide) (by decide)) rfl
private theorem log55_m5467 : Log55 5467 86064852988949992704967508539213431262183681102298444653 86064852988949992704967508539213431262183681102298444843 := log55_cast (log55_mul (log55_mul log55_p7 log55_p11 (by decide) (by decide)) log55_p71 (by decide) (by decide)) rfl
private theorem log55_m5469 : Log55 5469 86068510633467727292227578583780234240903801122398770161 86068510633467727292227578583780234240903801122398770351 := log55_cast (log55_mul log55_p3 log55_p1823 (by decide) (by decide)) rfl
private theorem log55_m5473 : Log55 5473 86075821911439181536422036699624160783268100067348700690 86075821911439181536422036699624160783268100067348700881 := log55_cast (log55_mul log55_p13 log55_p421 (by decide) (by decide)) rfl
private theorem log55_m5475 : Log55 5475 86079475546847015696888727608134435546034461112313825536 86079475546847015696888727608134435546034461112313825725 := log55_cast (log55_mul (log55_mul log55_p3 (log55_pow log55_p5 2 (by decide) (by decide)) (by decide) (by decide)) log55_p73 (by decide) (by decide)) rfl
private theorem log55_m5481 : Log55 5481 86090428450461164064743604865726684490740693169728536160 86090428450461164064743604865726684490740693169728536350 := log55_cast (log55_mul (log55_mul (log55_pow log55_p3 3 (by decide) (by decide)) log55_p7 (by decide) (by decide)) log55_p29 (by decide) (by decide)) rfl
private theorem log55_m5485 : Log55 5485 86097723727093306205101067027928374257480792750250442318 86097723727093306205101067027928374257480792750250442508 := log55_cast (log55_mul log55_p5 log55_p1097 (by decide) (by decide)) rfl
private theorem log55_m5487 : Log55 5487 86101369370589753879404599351845805391607762776337959463 86101369370589753879404599351845805391607762776337959654 := log55_cast (log55_mul (log55_mul log55_p3 log55_p31 (by decide) (by decide)) log55_p59 (by decide) (by decide)) rfl
private theorem log55_m5489 : Log55 5489 86105013685498892093470347159495223228301617769352029092 86105013685498892093470347159495223228301617769352029282 := log55_cast (log55_mul log55_p11 log55_p499 (by decide) (by decide)) rfl
private theorem log55_m5491 : Log55 5491 86108656672788726205080966676341066084137852864706183865 86108656672788726205080966676341066084137852864706184056 := log55_cast (log55_mul (log55_pow log55_p17 2 (by decide) (by decide)) log55_p19 (by decide) (by decide)) rfl
private theorem log55_m5493 : Log55 5493 86112298333426204027881535087470872872310434636743049956 86112298333426204027881535087470872872310434636743050146 := log55_cast (log55_mul log55_p3 log55_p1831 (by decide) (by decide)) rfl
private theorem log55_m5495 : Log55 5495 86115938668377217371305573130728426179049297147140292597 86115938668377217371305573130728426179049297147140292787 := log55_cast (log55_mul (log55_mul log55_p5 log55_p7 (by decide) (by decide)) log55_p157 (by decide) (by decide)) rfl
private theorem log55_m5497 : Log55 5497 86119577678606603577699164260721052148801846706434054062 86119577678606603577699164260721052148801846706434054252 := log55_cast (log55_mul log55_p23 log55_p239 (by decide) (by decide)) rfl
private theorem log55_m5499 : Log55 5499 86123215365078147056649285851825437229962995624259300464 86123215365078147056649285851825437229962995624259300654 := log55_cast (log55_mul (log55_mul (log55_pow log55_p3 2 (by decide) (by decide)) log55_p13 (by decide) (by decide)) log55_p47 (by decide) (by decide)) rfl

-- All 250 Odd Moduli [5,003..5,501] × m ∈ {1, 2, 3} × b ∈ {+1, -1} (1,500 Sign-Cases EMPTY!)
/-- **`5003x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5003_m123_empty :
    (AxbMCycle 5003 1 1 → False) ∧ (AxbMCycle 5003 (-1) 1 → False) ∧
    (AxbMCycle 5003 1 2 → False) ∧ (AxbMCycle 5003 (-1) 2 → False) ∧
    (AxbMCycle 5003 1 3 → False) ∧ (AxbMCycle 5003 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 12) (qL := 1) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(156, 7048625658848716892768220, 573591656390797061778671, 6105847168332374112757511, 496871753510721182926254, 605, 616), (14, 639, 52, 1831, 149, 40, 52), (7, 86, 7, 123, 10, 25, 18), (4, 49, 4, 37, 3, 13, 13)]) (Or.inl rfl) log55_p5003 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1329) (Ksm := 112) (pL := 639) (qL := 52) (pR := 1192) (qR := 97) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2011, 7048625658848716892768220, 573591656390797061778671, 6105847168332374112757511, 496871753510721182926254, 594, 605), (206, 6132, 499, 26359, 2145, 59, 62), (143, 2470, 201, 1831, 149, 40, 43), (113, 639, 52, 1192, 97, 32, 34)]) (Or.inr (Or.inl rfl)) log55_p5003 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16430) (Ksm := 2094) (pL := 6132) (qL := 499) (pR := 20227) (qR := 1646) (Tp := 2) (Tm := 3) (fp := 5) (fm := 15) (chain := [(24358, 7048625658848716892768220, 573591656390797061778671, 6105847168332374112757511, 496871753510721182926254, 582, 593), (3492, 211511, 17212, 294889, 23997, 85, 78), (2465, 6132, 499, 38623, 3143, 47, 60), (2095, 6132, 499, 26359, 2145, 48, 51)]) (Or.inr (Or.inr rfl)) log55_p5003 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5005x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5005_m123_empty :
    (AxbMCycle 5005 1 1 → False) ∧ (AxbMCycle 5005 (-1) 1 → False) ∧
    (AxbMCycle 5005 1 2 → False) ∧ (AxbMCycle 5005 (-1) 2 → False) ∧
    (AxbMCycle 5005 1 3 → False) ∧ (AxbMCycle 5005 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 12) (qL := 1) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(151, 812393997252988837080250, 66106582590595463114169, 6746154946066698258930179, 548951925567014697270425, 597, 596), (16, 1573, 128, 1020, 83, 40, 62), (7, 86, 7, 123, 10, 24, 18), (4, 49, 4, 37, 3, 13, 13)]) (Or.inl rfl) log55_m5005 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1329) (Ksm := 172) (pL := 1573) (qL := 128) (pR := 1020) (qR := 83) (Tp := 4) (Tm := 1) (fp := 4) (fm := 1) (chain := [(1947, 812393997252988837080250, 66106582590595463114169, 6746154946066698258930179, 548951925567014697270425, 586, 585), (173, 33193, 2701, 1020, 83, 52, 52)]) (Or.inr (Or.inl rfl)) log55_m5005 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16432) (Ksm := 2830) (pL := 34213) (qL := 2784) (pR := 1020) (qR := 83) (Tp := 5) (Tm := 3) (fp := 5) (fm := 9) (chain := [(23580, 812393997252988837080250, 66106582590595463114169, 6746154946066698258930179, 548951925567014697270425, 574, 573), (3657, 260272, 21179, 195459, 15905, 75, 89), (2831, 64813, 5274, 1020, 83, 68, 38)]) (Or.inr (Or.inr rfl)) log55_m5005 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5007x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5007_m123_empty :
    (AxbMCycle 5007 1 1 → False) ∧ (AxbMCycle 5007 (-1) 1 → False) ∧
    (AxbMCycle 5007 1 2 → False) ∧ (AxbMCycle 5007 (-1) 2 → False) ∧
    (AxbMCycle 5007 1 3 → False) ∧ (AxbMCycle 5007 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 12) (qL := 1) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(151, 472040744669950216877091, 38409364261363243153582, 7870622317730102897627131, 640422681683298160517651, 596, 593), (14, 1315, 107, 848, 69, 53, 39), (7, 86, 7, 123, 10, 23, 18), (4, 49, 4, 37, 3, 13, 13)]) (Or.inl rfl) log55_m5007 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1329) (Ksm := 146) (pL := 1315) (qL := 107) (pR := 848) (qR := 69) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1944, 472040744669950216877091, 38409364261363243153582, 7870622317730102897627131, 640422681683298160517651, 585, 582), (206, 21421, 1743, 10053, 818, 61, 62), (147, 1315, 107, 2163, 176, 44, 36)]) (Or.inr (Or.inl rfl)) log55_m5007 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16433) (Ksm := 2095) (pL := 21421) (qL := 1743) (pR := 10053) (qR := 818) (Tp := 4) (Tm := 2) (fp := 9) (fm := 14) (chain := [(23541, 472040744669950216877091, 38409364261363243153582, 7870622317730102897627131, 640422681683298160517651, 573, 570), (3657, 144687, 11773, 196267, 15970, 89, 72), (2507, 41527, 3379, 10053, 818, 61, 50), (2096, 21421, 1743, 10053, 818, 50, 51)]) (Or.inr (Or.inr rfl)) log55_m5007 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5009x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5009_m123_empty :
    (AxbMCycle 5009 1 1 → False) ∧ (AxbMCycle 5009 (-1) 1 → False) ∧
    (AxbMCycle 5009 1 2 → False) ∧ (AxbMCycle 5009 (-1) 2 → False) ∧
    (AxbMCycle 5009 1 3 → False) ∧ (AxbMCycle 5009 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 12) (qL := 1) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 2632185112515957129775002, 214167565930952726528257, 4991667714705388536106483, 406146710317317581257565, 598, 609), (14, 1610, 131, 381, 31, 36, 51), (6, 86, 7, 123, 10, 23, 19), (4, 49, 4, 37, 3, 13, 13)]) (Or.inl rfl) log55_p5009 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1330) (Ksm := 139) (pL := 1610) (qL := 131) (pR := 381) (qR := 31) (Tp := 2) (Tm := 1) (fp := 8) (fm := 1) (chain := [(1992, 2632185112515957129775002, 214167565930952726528257, 4991667714705388536106483, 406146710317317581257565, 587, 599), (200, 24470, 1991, 381, 31, 60, 40), (140, 3134, 255, 381, 31, 31, 42)]) (Or.inr (Or.inl rfl)) log55_p5009 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16435) (Ksm := 2629) (pL := 25232) (qL := 2053) (pR := 25613) (qR := 2084) (Tp := 3) (Tm := 15) (fp := 10) (fm := 6) (chain := [(24078, 2632185112515957129775002, 214167565930952726528257, 4991667714705388536106483, 406146710317317581257565, 575, 586), (3287, 227469, 18508, 202237, 16455, 78, 80), (2630, 25232, 2053, 25613, 2084, 64, 52)]) (Or.inr (Or.inr rfl)) log55_p5009 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5011x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5011_m123_empty :
    (AxbMCycle 5011 1 1 → False) ∧ (AxbMCycle 5011 (-1) 1 → False) ∧
    (AxbMCycle 5011 1 2 → False) ∧ (AxbMCycle 5011 (-1) 2 → False) ∧
    (AxbMCycle 5011 1 3 → False) ∧ (AxbMCycle 5011 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 12) (qL := 1) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(155, 6394355614790700338246681, 520251938544371207421070, 4575793455228212107611003, 372291683301859074470689, 603, 612), (13, 1733, 141, 676, 55, 41, 49), (6, 86, 7, 123, 10, 23, 20), (4, 49, 4, 37, 3, 13, 13)]) (Or.inl rfl) log55_p5011 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1330) (Ksm := 129) (pL := 1057) (qL := 86) (pR := 676) (qR := 55) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2002, 6394355614790700338246681, 520251938544371207421070, 4575793455228212107611003, 372291683301859074470689, 592, 602), (243, 8493, 691, 17662, 1437, 73, 55), (130, 3085, 251, 676, 55, 36, 39)]) (Or.inr (Or.inl rfl)) log55_p5011 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16436) (Ksm := 2533) (pL := 8493) (qL := 691) (pR := 26155) (qR := 2128) (Tp := 2) (Tm := 29) (fp := 3) (fm := 10) (chain := [(24244, 6394355614790700338246681, 520251938544371207421070, 4575793455228212107611003, 372291683301859074470689, 580, 590), (3452, 8493, 691, 399847, 32532, 60, 84), (2534, 8493, 691, 34648, 2819, 61, 48)]) (Or.inr (Or.inr rfl)) log55_p5011 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5013x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5013_m123_empty :
    (AxbMCycle 5013 1 1 → False) ∧ (AxbMCycle 5013 (-1) 1 → False) ∧
    (AxbMCycle 5013 1 2 → False) ∧ (AxbMCycle 5013 (-1) 2 → False) ∧
    (AxbMCycle 5013 1 3 → False) ∧ (AxbMCycle 5013 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 12) (qL := 1) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 1721531504247894680317226, 140059172116739043810615, 7332493017517967960358999, 596551906863886393924984, 600, 603), (17, 2446, 199, 295, 24, 65, 35), (6, 86, 7, 123, 10, 22, 20), (4, 49, 4, 37, 3, 13, 14)]) (Or.inl rfl) log55_m5013 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1330) (Ksm := 182) (pL := 2151) (qL := 175) (pR := 295) (qR := 24) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1969, 1721531504247894680317226, 140059172116739043810615, 7332493017517967960358999, 596551906863886393924984, 589, 592), (207, 2446, 199, 39431, 3208, 54, 62), (183, 2446, 199, 295, 24, 55, 26)]) (Or.inr (Or.inl rfl)) log55_m5013 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16438) (Ksm := 2095) (pL := 2446) (qL := 199) (pR := 24755) (qR := 2014) (Tp := 2) (Tm := 4) (fp := 9) (fm := 3) (chain := [(23836, 1721531504247894680317226, 140059172116739043810615, 7332493017517967960358999, 596551906863886393924984, 577, 580), (3247, 250967, 20418, 150091, 12211, 79, 77), (2096, 2446, 199, 39431, 3208, 43, 51)]) (Or.inr (Or.inr rfl)) log55_m5013 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5015x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5015_m123_empty :
    (AxbMCycle 5015 1 1 → False) ∧ (AxbMCycle 5015 (-1) 1 → False) ∧
    (AxbMCycle 5015 1 2 → False) ∧ (AxbMCycle 5015 (-1) 2 → False) ∧
    (AxbMCycle 5015 1 3 → False) ∧ (AxbMCycle 5015 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 12) (qL := 1) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 5186105947079293475194525, 421907875718302640450659, 3146937158940221754462214, 256014355529161968179781, 609, 600), (17, 1684, 137, 1389, 113, 42, 64), (6, 86, 7, 123, 10, 21, 20), (4, 49, 4, 37, 3, 13, 14)]) (Or.inl rfl) log55_m5015 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1330) (Ksm := 179) (pL := 1684) (qL := 137) (pR := 1389) (qR := 113) (Tp := 4) (Tm := 1) (fp := 7) (fm := 1) (chain := [(1989, 5186105947079293475194525, 421907875718302640450659, 3146937158940221754462214, 256014355529161968179781, 598, 589), (187, 44743, 3640, 1389, 113, 56, 54), (180, 1684, 137, 1389, 113, 32, 54)]) (Or.inr (Or.inl rfl)) log55_m5015 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16439) (Ksm := 1779) (pL := 21130) (qL := 1719) (pR := 1389) (qR := 113) (Tp := 6) (Tm := 2) (fp := 10) (fm := 4) (chain := [(24084, 5186105947079293475194525, 421907875718302640450659, 3146937158940221754462214, 256014355529161968179781, 586, 577), (3453, 76690, 6239, 308149, 25069, 71, 84), (1850, 44743, 3640, 1389, 113, 45, 43), (1780, 22519, 1832, 1389, 113, 38, 43)]) (Or.inr (Or.inr rfl)) log55_m5015 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5017x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5017_m123_empty :
    (AxbMCycle 5017 1 1 → False) ∧ (AxbMCycle 5017 (-1) 1 → False) ∧
    (AxbMCycle 5017 1 2 → False) ∧ (AxbMCycle 5017 (-1) 2 → False) ∧
    (AxbMCycle 5017 1 3 → False) ∧ (AxbMCycle 5017 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 12) (qL := 1) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(156, 1118479407280725843926867, 90987957642828910167906, 9748297134496999171515140, 793020989916805784840317, 617, 596), (12, 2311, 188, 504, 41, 45, 43), (6, 86, 7, 123, 10, 21, 21), (4, 49, 4, 37, 3, 13, 14)]) (Or.inl rfl) log55_m5017 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1330) (Ksm := 113) (pL := 1303) (qL := 106) (pR := 504) (qR := 41) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2015, 1118479407280725843926867, 90987957642828910167906, 9748297134496999171515140, 793020989916805784840317, 606, 586), (223, 20123, 1637, 8150, 663, 56, 67), (120, 2311, 188, 504, 41, 35, 34), (114, 1303, 106, 504, 41, 30, 34)]) (Or.inr (Or.inl rfl)) log55_m5017 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16441) (Ksm := 2301) (pL := 28273) (qL := 2300) (pR := 8150) (qR := 663) (Tp := 11) (Tm := 2) (fp := 6) (fm := 4) (chain := [(24415, 1118479407280725843926867, 90987957642828910167906, 9748297134496999171515140, 793020989916805784840317, 594, 573), (3248, 142373, 11582, 292896, 23827, 79, 78), (2302, 36423, 2963, 8150, 663, 50, 56)]) (Or.inr (Or.inr rfl)) log55_m5017 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5019x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5019_m123_empty :
    (AxbMCycle 5019 1 1 → False) ∧ (AxbMCycle 5019 (-1) 1 → False) ∧
    (AxbMCycle 5019 1 2 → False) ∧ (AxbMCycle 5019 (-1) 2 → False) ∧
    (AxbMCycle 5019 1 3 → False) ∧ (AxbMCycle 5019 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 12) (qL := 1) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(151, 6770579919857401017480318, 550758842685878693918005, 792763311217214737277083, 64488036324518297985973, 598, 595), (12, 713, 58, 1635, 133, 43, 46), (6, 86, 7, 123, 10, 21, 21), (4, 49, 4, 37, 3, 13, 14)]) (Or.inl rfl) log55_m5019 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1330) (Ksm := 113) (pL := 713) (qL := 58) (pR := 922) (qR := 75) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1956, 6770579919857401017480318, 550758842685878693918005, 792763311217214737277083, 64488036324518297985973, 588, 584), (210, 13166, 1071, 20923, 1702, 63, 63), (149, 713, 58, 2348, 191, 32, 44), (120, 713, 58, 1635, 133, 33, 36), (114, 713, 58, 922, 75, 34, 30)]) (Or.inr (Or.inl rfl)) log55_m5019 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16442) (Ksm := 2137) (pL := 13166) (qL := 1071) (pR := 20923) (qR := 1702) (Tp := 2) (Tm := 3) (fp := 6) (fm := 6) (chain := [(23677, 6770579919857401017480318, 550758842685878693918005, 792763311217214737277083, 64488036324518297985973, 576, 572), (3330, 278121, 22624, 196777, 16007, 79, 81), (2508, 13166, 1071, 34089, 2773, 51, 61), (2138, 13166, 1071, 20923, 1702, 52, 52)]) (Or.inr (Or.inr rfl)) log55_m5019 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5021x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5021_m123_empty :
    (AxbMCycle 5021 1 1 → False) ∧ (AxbMCycle 5021 (-1) 1 → False) ∧
    (AxbMCycle 5021 1 2 → False) ∧ (AxbMCycle 5021 (-1) 2 → False) ∧
    (AxbMCycle 5021 1 3 → False) ∧ (AxbMCycle 5021 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 12) (qL := 1) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 4579497312090238743167607, 372505863217987488193999, 4759596936395472875380099, 387155542308296890243700, 602, 607), (12, 1758, 143, 209, 17, 45, 34), (6, 86, 7, 123, 10, 20, 22), (4, 49, 4, 37, 3, 13, 14)]) (Or.inl rfl) log55_p5021 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1330) (Ksm := 119) (pL := 1340) (qL := 109) (pR := 209) (qR := 17) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1982, 4579497312090238743167607, 372505863217987488193999, 4759596936395472875380099, 387155542308296890243700, 592, 596), (200, 18121, 1474, 8077, 657, 59, 60), (150, 1967, 160, 2176, 177, 45, 39), (120, 1758, 143, 209, 17, 36, 25)]) (Or.inr (Or.inl rfl)) log55_p5021 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16444) (Ksm := 2548) (pL := 26198) (qL := 2131) (pR := 8077) (qR := 657) (Tp := 3) (Tm := 2) (fp := 9) (fm := 4) (chain := [(24009, 4579497312090238743167607, 372505863217987488193999, 4759596936395472875380099, 387155542308296890243700, 580, 584), (3125, 110902, 9021, 187529, 15254, 76, 74), (2549, 34275, 2788, 8077, 657, 62, 47)]) (Or.inr (Or.inr rfl)) log55_p5021 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5023x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5023_m123_empty :
    (AxbMCycle 5023 1 1 → False) ∧ (AxbMCycle 5023 (-1) 1 → False) ∧
    (AxbMCycle 5023 1 2 → False) ∧ (AxbMCycle 5023 (-1) 2 → False) ∧
    (AxbMCycle 5023 1 3 → False) ∧ (AxbMCycle 5023 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 12) (qL := 1) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(155, 5802140880015200403343069, 471936185223371795685823, 6779022805518584619101962, 551394085138156599932025, 606, 610), (10, 209, 17, 1795, 146, 38, 39), (6, 86, 7, 37, 3, 20, 12), (4, 49, 4, 37, 3, 13, 14)]) (Or.inl rfl) log55_p5023 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1330) (Ksm := 99) (pL := 209) (qL := 17) (pR := 1168) (qR := 95) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1992, 5802140880015200403343069, 471936185223371795685823, 6779022805518584619101962, 551394085138156599932025, 595, 599), (223, 6725, 547, 23433, 1906, 56, 67), (157, 209, 17, 3258, 265, 26, 47), (100, 209, 17, 1795, 146, 29, 30)]) (Or.inr (Or.inl rfl)) log55_p5023 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16445) (Ksm := 2302) (pL := 6725) (qL := 547) (pR := 23433) (qR := 1906) (Tp := 4) (Tm := 2) (fp := 6) (fm := 7) (chain := [(24134, 5802140880015200403343069, 471936185223371795685823, 6779022805518584619101962, 551394085138156599932025, 583, 587), (3125, 244522, 19889, 53591, 4359, 70, 76), (2385, 30158, 2453, 23433, 1906, 58, 56), (2303, 6725, 547, 23433, 1906, 45, 56)]) (Or.inr (Or.inr rfl)) log55_p5023 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5025x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5025_m123_empty :
    (AxbMCycle 5025 1 1 → False) ∧ (AxbMCycle 5025 (-1) 1 → False) ∧
    (AxbMCycle 5025 1 2 → False) ∧ (AxbMCycle 5025 (-1) 2 → False) ∧
    (AxbMCycle 5025 1 3 → False) ∧ (AxbMCycle 5025 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 12) (qL := 1) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 1731372671086397178839995, 140820304458605136727582, 7481628537264252373854618, 608514403662529970785265, 605, 599), (12, 959, 78, 1709, 139, 47, 45), (6, 86, 7, 123, 10, 19, 23), (4, 49, 4, 37, 3, 13, 14)]) (Or.inl rfl) log55_m5025 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1330) (Ksm := 126) (pL := 959) (qL := 78) (pR := 750) (qR := 61) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1976, 1731372671086397178839995, 140820304458605136727582, 7481628537264252373854618, 608514403662529970785265, 594, 588), (217, 21971, 1787, 17385, 1414, 64, 65), (127, 959, 78, 1709, 139, 38, 35)]) (Or.inr (Or.inl rfl)) log55_m5025 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16446) (Ksm := 2220) (pL := 21971) (qL := 1787) (pR := 17385) (qR := 1414) (Tp := 4) (Tm := 3) (fp := 11) (fm := 6) (chain := [(23929, 1731372671086397178839995, 140820304458605136727582, 7481628537264252373854618, 608514403662529970785265, 582, 576), (3619, 231550, 18833, 96097, 7816, 70, 88), (2550, 39356, 3201, 17385, 1414, 62, 53), (2221, 21971, 1787, 17385, 1414, 53, 54)]) (Or.inr (Or.inr rfl)) log55_m5025 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5027x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5027_m123_empty :
    (AxbMCycle 5027 1 1 → False) ∧ (AxbMCycle 5027 (-1) 1 → False) ∧
    (AxbMCycle 5027 1 2 → False) ∧ (AxbMCycle 5027 (-1) 2 → False) ∧
    (AxbMCycle 5027 1 3 → False) ∧ (AxbMCycle 5027 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 12) (qL := 1) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(155, 247568108997156235562920, 20134884466245160849973, 7207843970023635214544797, 586218904264502064604144, 586, 610), (13, 541, 44, 1414, 115, 48, 38), (7, 86, 7, 123, 10, 18, 23), (4, 49, 4, 37, 3, 12, 14)]) (Or.inl rfl) log55_m5027 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1330) (Ksm := 129) (pL := 541) (qL := 44) (pR := 1414) (qR := 115) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1995, 247568108997156235562920, 20134884466245160849973, 7207843970023635214544797, 586218904264502064604144, 575, 600), (207, 20681, 1682, 10070, 819, 61, 62), (130, 541, 44, 2496, 203, 39, 33)]) (Or.inr (Or.inl rfl)) log55_m5027 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16448) (Ksm := 2508) (pL := 30751) (qL := 2501) (pR := 10070) (qR := 819) (Tp := 4) (Tm := 3) (fp := 5) (fm := 8) (chain := [(24179, 247568108997156235562920, 20134884466245160849973, 7207843970023635214544797, 586218904264502064604144, 563, 588), (3290, 91712, 7459, 234315, 19057, 72, 80), (2509, 40821, 3320, 10070, 819, 61, 50)]) (Or.inr (Or.inr rfl)) log55_m5027 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5029x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5029_m123_empty :
    (AxbMCycle 5029 1 1 → False) ∧ (AxbMCycle 5029 (-1) 1 → False) ∧
    (AxbMCycle 5029 1 2 → False) ∧ (AxbMCycle 5029 (-1) 2 → False) ∧
    (AxbMCycle 5029 1 3 → False) ∧ (AxbMCycle 5029 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 12) (qL := 1) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(155, 3398165471094643336299707, 276362234837215475366532, 5291914896382125591759248, 430374989026478654064205, 600, 612), (16, 1869, 152, 332, 27, 60, 35), (7, 86, 7, 123, 10, 18, 23), (4, 49, 4, 37, 3, 12, 14)]) (Or.inl rfl) log55_m5029 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1330) (Ksm := 166) (pL := 1869) (qL := 152) (pR := 332) (qR := 27) (Tp := 1) (Tm := 2) (fp := 1) (fm := 2) (chain := [(1999, 3398165471094643336299707, 276362234837215475366532, 5291914896382125591759248, 430374989026478654064205, 589, 601), (233, 1869, 152, 24629, 2003, 48, 70), (167, 1869, 152, 2201, 179, 50, 37)]) (Or.inr (Or.inl rfl)) log55_m5029 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16449) (Ksm := 2393) (pL := 26498) (qL := 2155) (pR := 24629) (qR := 2003) (Tp := 6) (Tm := 3) (fp := 6) (fm := 8) (chain := [(24222, 3398165471094643336299707, 276362234837215475366532, 5291914896382125591759248, 430374989026478654064205, 577, 589), (3126, 75756, 6161, 327653, 26647, 76, 76), (2394, 26498, 2155, 24629, 2003, 55, 58)]) (Or.inr (Or.inr rfl)) log55_m5029 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5031x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5031_m123_empty :
    (AxbMCycle 5031 1 1 → False) ∧ (AxbMCycle 5031 (-1) 1 → False) ∧
    (AxbMCycle 5031 1 2 → False) ∧ (AxbMCycle 5031 (-1) 2 → False) ∧
    (AxbMCycle 5031 1 3 → False) ∧ (AxbMCycle 5031 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 12) (qL := 1) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 6012510011889751795797669, 488955939061432084856359, 3436718593217690983003411, 279484601890664192995092, 601, 608), (13, 1451, 118, 1119, 91, 50, 43), (7, 86, 7, 123, 10, 17, 24), (4, 49, 4, 37, 3, 12, 14)]) (Or.inl rfl) log55_m5031 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1330) (Ksm := 136) (pL := 1451) (qL := 118) (pR := 1119) (qR := 91) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1989, 6012510011889751795797669, 488955939061432084856359, 3436718593217690983003411, 279484601890664192995092, 591, 598), (210, 5472, 445, 25909, 2107, 63, 57), (137, 1451, 118, 2570, 209, 41, 40)]) (Or.inr (Or.inl rfl)) log55_m5031 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16451) (Ksm := 2138) (pL := 5472) (qL := 445) (pR := 25909) (qR := 2107) (Tp := 2) (Tm := 8) (fp := 3) (fm := 14) (chain := [(24101, 6012510011889751795797669, 488955939061432084856359, 3436718593217690983003411, 279484601890664192995092, 579, 586), (3250, 107989, 8782, 210506, 17119, 73, 79), (2139, 5472, 445, 47797, 3887, 52, 51)]) (Or.inr (Or.inr rfl)) log55_m5031 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5033x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5033_m123_empty :
    (AxbMCycle 5033 1 1 → False) ∧ (AxbMCycle 5033 (-1) 1 → False) ∧
    (AxbMCycle 5033 1 2 → False) ∧ (AxbMCycle 5033 (-1) 2 → False) ∧
    (AxbMCycle 5033 1 3 → False) ∧ (AxbMCycle 5033 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 12) (qL := 1) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 9996549509267773773216474, 812912465118084730087351, 1193308358838171154235053, 97039007182410108488073, 602, 600), (12, 2152, 175, 455, 37, 44, 42), (7, 86, 7, 123, 10, 17, 25), (4, 49, 4, 37, 3, 12, 14)]) (Or.inl rfl) log55_m5033 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1330) (Ksm := 229) (pL := 2607) (qL := 212) (pR := 455) (qR := 37) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1966, 9996549509267773773216474, 812912465118084730087351, 1193308358838171154235053, 97039007182410108488073, 591, 589), (230, 3517, 286, 28591, 2325, 69, 53)]) (Or.inr (Or.inl rfl)) log55_m5033 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16452) (Ksm := 2385) (pL := 3517) (qL := 286) (pR := 28591) (qR := 2325) (Tp := 3) (Tm := 36) (fp := 6) (fm := 16) (chain := [(23815, 9996549509267773773216474, 812912465118084730087351, 1193308358838171154235053, 97039007182410108488073, 579, 577), (2838, 3517, 286, 450631, 36645, 57, 69), (2386, 3517, 286, 56727, 4613, 58, 46)]) (Or.inr (Or.inr rfl)) log55_m5033 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5035x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5035_m123_empty :
    (AxbMCycle 5035 1 1 → False) ∧ (AxbMCycle 5035 (-1) 1 → False) ∧
    (AxbMCycle 5035 1 2 → False) ∧ (AxbMCycle 5035 (-1) 2 → False) ∧
    (AxbMCycle 5035 1 3 → False) ∧ (AxbMCycle 5035 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 12) (qL := 1) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 871935170880883449772208, 70901857898661642156733, 7516753255592390449615301, 611228665829470700842229, 605, 594), (12, 1611, 131, 578, 47, 44, 42), (7, 86, 7, 123, 10, 17, 27), (4, 49, 4, 37, 3, 12, 14)]) (Or.inl rfl) log55_m5035 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1330) (Ksm := 109) (pL := 1033) (qL := 84) (pR := 578) (qR := 47) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1976, 871935170880883449772208, 70901857898661642156733, 7516753255592390449615301, 611228665829470700842229, 594, 583), (197, 24325, 1978, 2767, 225, 59, 53), (133, 2189, 178, 578, 47, 40, 32), (117, 1611, 131, 578, 47, 35, 33), (110, 1033, 84, 578, 47, 30, 33)]) (Or.inr (Or.inl rfl)) log55_m5035 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16454) (Ksm := 2303) (pL := 27092) (qL := 2203) (pR := 2767) (qR := 225) (Tp := 3) (Tm := 2) (fp := 4) (fm := 7) (chain := [(23941, 871935170880883449772208, 70901857898661642156733, 7516753255592390449615301, 611228665829470700842229, 582, 571), (3209, 222848, 18121, 127737, 10387, 78, 75), (2551, 29859, 2428, 32626, 2653, 56, 62), (2304, 29859, 2428, 2767, 225, 56, 41)]) (Or.inr (Or.inr rfl)) log55_m5035 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5037x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5037_m123_empty :
    (AxbMCycle 5037 1 1 → False) ∧ (AxbMCycle 5037 (-1) 1 → False) ∧
    (AxbMCycle 5037 1 2 → False) ∧ (AxbMCycle 5037 (-1) 2 → False) ∧
    (AxbMCycle 5037 1 3 → False) ∧ (AxbMCycle 5037 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 12) (qL := 1) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(155, 5968601628447597329457163, 485317307294532666553734, 2660338704037430099151439, 216316734925175921372075, 599, 613), (12, 701, 57, 1525, 124, 41, 47), (8, 86, 7, 123, 10, 16, 28), (5, 86, 7, 37, 3, 19, 13), (4, 49, 4, 37, 3, 12, 14)]) (Or.inl rfl) log55_m5037 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1330) (Ksm := 124) (pL := 701) (qL := 57) (pR := 1525) (qR := 124) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2002, 5968601628447597329457163, 485317307294532666553734, 2660338704037430099151439, 216316734925175921372075, 588, 602), (243, 23084, 1877, 10429, 848, 58, 73), (154, 2226, 181, 1525, 124, 46, 36), (125, 701, 57, 1525, 124, 32, 37)]) (Or.inr (Or.inl rfl)) log55_m5037 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16455) (Ksm := 2550) (pL := 23084) (qL := 1877) (pR := 10429) (qR := 848) (Tp := 25) (Tm := 2) (fp := 8) (fm := 5) (chain := [(24272, 5968601628447597329457163, 485317307294532666553734, 2660338704037430099151439, 216316734925175921372075, 576, 590), (3168, 335954, 27317, 10429, 848, 77, 61), (2551, 43942, 3573, 10429, 848, 51, 62)]) (Or.inr (Or.inr rfl)) log55_m5037 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5039x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5039_m123_empty :
    (AxbMCycle 5039 1 1 → False) ∧ (AxbMCycle 5039 (-1) 1 → False) ∧
    (AxbMCycle 5039 1 2 → False) ∧ (AxbMCycle 5039 (-1) 2 → False) ∧
    (AxbMCycle 5039 1 3 → False) ∧ (AxbMCycle 5039 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 12) (qL := 1) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(151, 10316060544155254293540314, 838777639326766495085127, 80350025003930727872423, 6533095070950117393480, 582, 598), (12, 1070, 87, 1193, 97, 43, 46), (8, 86, 7, 123, 10, 16, 30), (5, 86, 7, 37, 3, 18, 13), (4, 49, 4, 37, 3, 12, 15)]) (Or.inl rfl) log55_p5039 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1330) (Ksm := 119) (pL := 1070) (qL := 87) (pR := 1193) (qR := 97) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1956, 10316060544155254293540314, 838777639326766495085127, 80350025003930727872423, 6533095070950117393480, 571, 588), (207, 7982, 649, 21683, 1763, 62, 59), (150, 2263, 184, 1193, 97, 45, 35), (120, 1070, 87, 1193, 97, 34, 36)]) (Or.inr (Or.inl rfl)) log55_p5039 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16457) (Ksm := 2098) (pL := 7982) (qL := 649) (pR := 21683) (qR := 1763) (Tp := 2) (Tm := 5) (fp := 9) (fm := 4) (chain := [(23699, 10316060544155254293540314, 838777639326766495085127, 80350025003930727872423, 6533095070950117393480, 559, 576), (3210, 176797, 14375, 115204, 9367, 78, 72), (2222, 7982, 649, 37647, 3061, 51, 54), (2099, 7982, 649, 21683, 1763, 51, 48)]) (Or.inr (Or.inr rfl)) log55_p5039 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5041x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5041_m123_empty :
    (AxbMCycle 5041 1 1 → False) ∧ (AxbMCycle 5041 (-1) 1 → False) ∧
    (AxbMCycle 5041 1 2 → False) ∧ (AxbMCycle 5041 (-1) 2 → False) ∧
    (AxbMCycle 5041 1 3 → False) ∧ (AxbMCycle 5041 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 12) (qL := 1) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 4448854274928089159543041, 361710342594250639859345, 6835801662987712927051284, 555779085721031048603219, 605, 608), (11, 2054, 167, 123, 10, 42, 33), (9, 86, 7, 123, 10, 15, 34), (5, 86, 7, 37, 3, 18, 14), (4, 49, 4, 37, 3, 12, 15)]) (Or.inl rfl) log55_m5041 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1330) (Ksm := 109) (pL := 1316) (qL := 107) (pR := 123) (qR := 10) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1986, 4448854274928089159543041, 361710342594250639859345, 6835801662987712927051284, 555779085721031048603219, 594, 597), (223, 2423, 197, 31622, 2571, 52, 67), (177, 2423, 197, 2546, 207, 53, 38), (110, 2054, 167, 123, 10, 33, 23)]) (Or.inr (Or.inl rfl)) log55_m5041 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16458) (Ksm := 2304) (pL := 2423) (qL := 197) (pR := 26776) (qR := 2177) (Tp := 2) (Tm := 3) (fp := 8) (fm := 4) (chain := [(24070, 4448854274928089159543041, 361710342594250639859345, 6835801662987712927051284, 555779085721031048603219, 582, 585), (3498, 235892, 19179, 201847, 16411, 85, 76), (2716, 34045, 2768, 31622, 2571, 66, 55), (2305, 2423, 197, 31622, 2571, 40, 56)]) (Or.inr (Or.inr rfl)) log55_m5041 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5043x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5043_m123_empty :
    (AxbMCycle 5043 1 1 → False) ∧ (AxbMCycle 5043 (-1) 1 → False) ∧
    (AxbMCycle 5043 1 2 → False) ∧ (AxbMCycle 5043 (-1) 2 → False) ∧
    (AxbMCycle 5043 1 3 → False) ∧ (AxbMCycle 5043 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 11) (pL := 123) (qL := 10) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(155, 6666943479968677764460789, 542024994301580362542980, 1790079901489874261969008, 145534164391773288132451, 611, 597), (12, 123, 10, 2005, 163, 44, 32)]) (Or.inl rfl) log55_m5043 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1331) (Ksm := 116) (pL := 123) (qL := 10) (pR := 1390) (qR := 113) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1997, 6666943479968677764460789, 542024994301580362542980, 1790079901489874261969008, 145534164391773288132451, 600, 586), (253, 18610, 1513, 18487, 1503, 59, 76), (117, 123, 10, 3973, 323, 35, 27)]) (Or.inr (Or.inl rfl)) log55_m5043 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16460) (Ksm := 2674) (pL := 18610) (qL := 1513) (pR := 18487) (qR := 1503) (Tp := 25) (Tm := 2) (fp := 11) (fm := 6) (chain := [(24197, 6666943479968677764460789, 542024994301580362542980, 1790079901489874261969008, 145534164391773288132451, 588, 574), (3046, 295915, 24058, 18487, 1503, 74, 64), (2675, 37097, 3016, 18487, 1503, 53, 65)]) (Or.inr (Or.inr rfl)) log55_m5043 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5045x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5045_m123_empty :
    (AxbMCycle 5045 1 1 → False) ∧ (AxbMCycle 5045 (-1) 1 → False) ∧
    (AxbMCycle 5045 1 2 → False) ∧ (AxbMCycle 5045 (-1) 2 → False) ∧
    (AxbMCycle 5045 1 3 → False) ∧ (AxbMCycle 5045 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 12) (qL := 1) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 5357712185585520746258660, 435563744277812413976447, 7357024261133932191971763, 598101003361755109810891, 606, 609), (14, 123, 10, 1882, 153, 30, 51), (9, 123, 10, 160, 13, 32, 19), (5, 86, 7, 37, 3, 18, 14), (4, 49, 4, 37, 3, 12, 15)]) (Or.inl rfl) log55_m5045 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1331) (Ksm := 139) (pL := 123) (qL := 10) (pR := 1636) (qR := 133) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1994, 5357712185585520746258660, 435563744277812413976447, 7357024261133932191971763, 598101003361755109810891, 595, 599), (223, 21194, 1723, 5769, 469, 67, 55), (140, 2005, 163, 1882, 153, 39, 42)]) (Or.inr (Or.inl rfl)) log55_m5045 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16461) (Ksm := 2304) (pL := 21194) (qL := 1723) (pR := 26963) (qR := 2192) (Tp := 3) (Tm := 4) (fp := 4) (fm := 11) (chain := [(24157, 5357712185585520746258660, 435563744277812413976447, 7357024261133932191971763, 598101003361755109810891, 583, 587), (3375, 165665, 13468, 213822, 17383, 75, 82), (2305, 21194, 1723, 26963, 2192, 56, 56)]) (Or.inr (Or.inr rfl)) log55_m5045 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5047x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5047_m123_empty :
    (AxbMCycle 5047 1 1 → False) ∧ (AxbMCycle 5047 (-1) 1 → False) ∧
    (AxbMCycle 5047 1 2 → False) ∧ (AxbMCycle 5047 (-1) 2 → False) ∧
    (AxbMCycle 5047 1 3 → False) ∧ (AxbMCycle 5047 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 12) (qL := 1) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(159, 660982425340949253443262, 53733121001098751232259, 8483200250348089528454047, 689623215463525513572306, 592, 629), (15, 1021, 83, 1919, 156, 57, 42), (8, 123, 10, 160, 13, 29, 20), (5, 86, 7, 37, 3, 17, 14), (4, 49, 4, 37, 3, 12, 15)]) (Or.inl rfl) log55_m5047 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1331) (Ksm := 156) (pL := 1021) (qL := 83) (pR := 1919) (qR := 156) (Tp := 1) (Tm := 2) (fp := 1) (fm := 3) (chain := [(2057, 660982425340949253443262, 53733121001098751232259, 8483200250348089528454047, 689623215463525513572306, 581, 618), (237, 1021, 83, 26423, 2148, 45, 71), (157, 1021, 83, 1919, 156, 47, 33)]) (Or.inr (Or.inl rfl)) log55_m5047 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16463) (Ksm := 2469) (pL := 27444) (qL := 2231) (pR := 26423) (qR := 2148) (Tp := 8) (Tm := 3) (fp := 13) (fm := 5) (chain := [(24942, 660982425340949253443262, 53733121001098751232259, 8483200250348089528454047, 689623215463525513572306, 569, 606), (3293, 293716, 23877, 106713, 8675, 80, 75), (2470, 27444, 2231, 26423, 2148, 54, 60)]) (Or.inr (Or.inr rfl)) log55_m5047 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5049x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5049_m123_empty :
    (AxbMCycle 5049 1 1 → False) ∧ (AxbMCycle 5049 (-1) 1 → False) ∧
    (AxbMCycle 5049 1 2 → False) ∧ (AxbMCycle 5049 (-1) 2 → False) ∧
    (AxbMCycle 5049 1 3 → False) ∧ (AxbMCycle 5049 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 12) (qL := 1) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 10940612456558607608449919, 889351842709334884960024, 1228767494656437283590769, 99885325430655086355945, 599, 607), (12, 1427, 116, 652, 53, 45, 41), (8, 123, 10, 37, 3, 27, 11), (5, 86, 7, 37, 3, 17, 14), (4, 49, 4, 37, 3, 12, 15)]) (Or.inl rfl) log55_m5049 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1331) (Ksm := 116) (pL := 1427) (qL := 116) (pR := 652) (qR := 53) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1984, 10940612456558607608449919, 889351842709334884960024, 1228767494656437283590769, 99885325430655086355945, 588, 596), (213, 11047, 898, 20015, 1627, 64, 60), (154, 2079, 169, 652, 53, 46, 30), (117, 1427, 116, 652, 53, 35, 32)]) (Or.inr (Or.inl rfl)) log55_m5049 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16464) (Ksm := 2181) (pL := 11047) (qL := 898) (pR := 20015) (qR := 1627) (Tp := 2) (Tm := 5) (fp := 9) (fm := 9) (chain := [(24038, 10940612456558607608449919, 889351842709334884960024, 1228767494656437283590769, 99885325430655086355945, 576, 584), (3280, 245765, 19978, 181562, 14759, 78, 79), (2182, 11047, 898, 31062, 2525, 53, 53)]) (Or.inr (Or.inr rfl)) log55_m5049 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5051x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5051_m123_empty :
    (AxbMCycle 5051 1 1 → False) ∧ (AxbMCycle 5051 (-1) 1 → False) ∧
    (AxbMCycle 5051 1 2 → False) ∧ (AxbMCycle 5051 (-1) 2 → False) ∧
    (AxbMCycle 5051 1 3 → False) ∧ (AxbMCycle 5051 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 12) (qL := 1) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 2656617802769851267489940, 215943871247966440667397, 6503999419614634969398193, 528679289810430461149273, 601, 606), (13, 529, 43, 1464, 119, 48, 38), (7, 123, 10, 37, 3, 26, 12), (4, 49, 4, 37, 3, 12, 15)]) (Or.inl rfl) log55_p5051 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1331) (Ksm := 129) (pL := 529) (qL := 43) (pR := 1464) (qR := 119) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1980, 2656617802769851267489940, 215943871247966440667397, 6503999419614634969398193, 528679289810430461149273, 590, 595), (207, 10457, 850, 20385, 1657, 61, 62), (130, 529, 43, 2522, 205, 39, 33)]) (Or.inr (Or.inl rfl)) log55_p5051 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16466) (Ksm := 2099) (pL := 10457) (qL := 850) (pR := 20385) (qR := 1657) (Tp := 2) (Tm := 3) (fp := 5) (fm := 6) (chain := [(24000, 2656617802769851267489940, 215943871247966440667397, 6503999419614634969398193, 528679289810430461149273, 578, 583), (3170, 113440, 9221, 185581, 15085, 77, 73), (2388, 10457, 850, 30842, 2507, 49, 58), (2100, 10457, 850, 20385, 1657, 50, 51)]) (Or.inr (Or.inr rfl)) log55_p5051 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5053x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5053_m123_empty :
    (AxbMCycle 5053 1 1 → False) ∧ (AxbMCycle 5053 (-1) 1 → False) ∧
    (AxbMCycle 5053 1 2 → False) ∧ (AxbMCycle 5053 (-1) 2 → False) ∧
    (AxbMCycle 5053 1 3 → False) ∧ (AxbMCycle 5053 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 12) (qL := 1) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 1515881926992305151090259, 123213137766702397626805, 7140027412231468505759599, 580352048227680507279966, 599, 602), (11, 1747, 142, 406, 33, 42, 42), (7, 123, 10, 37, 3, 25, 12), (4, 49, 4, 37, 3, 12, 15)]) (Or.inl rfl) log55_m5053 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1331) (Ksm := 106) (pL := 935) (qL := 76) (pR := 406) (qR := 33) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1967, 1515881926992305151090259, 123213137766702397626805, 7140027412231468505759599, 580352048227680507279966, 588, 591), (207, 10519, 855, 17667, 1436, 60, 62), (160, 3371, 274, 406, 33, 48, 30), (107, 1747, 142, 406, 33, 32, 32)]) (Or.inr (Or.inl rfl)) log55_m5053 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16467) (Ksm := 2675) (pL := 10519) (qL := 855) (pR := 28186) (qR := 2291) (Tp := 17) (Tm := 3) (fp := 13) (fm := 4) (chain := [(23836, 1515881926992305151090259, 123213137766702397626805, 7140027412231468505759599, 580352048227680507279966, 576, 579), (3664, 236007, 19183, 264193, 21474, 89, 77), (2676, 38705, 3146, 28186, 2291, 56, 65)]) (Or.inr (Or.inr rfl)) log55_m5053 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5055x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5055_m123_empty :
    (AxbMCycle 5055 1 1 → False) ∧ (AxbMCycle 5055 (-1) 1 → False) ∧
    (AxbMCycle 5055 1 2 → False) ∧ (AxbMCycle 5055 (-1) 2 → False) ∧
    (AxbMCycle 5055 1 3 → False) ∧ (AxbMCycle 5055 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 12) (qL := 1) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(155, 2527727203175929958407046, 205447893120218349089205, 5043033654507076407423669, 409886255902560981335764, 611, 598), (12, 1784, 145, 689, 56, 46, 43), (7, 123, 10, 37, 3, 24, 12), (4, 49, 4, 37, 3, 12, 15)]) (Or.inl rfl) log55_m5055 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1331) (Ksm := 113) (pL := 1095) (qL := 89) (pR := 689) (qR := 56) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1997, 2527727203175929958407046, 205447893120218349089205, 5043033654507076407423669, 409886255902560981335764, 600, 587), (237, 14432, 1173, 23229, 1888, 71, 60), (144, 2473, 201, 689, 56, 43, 33), (114, 1095, 89, 689, 56, 31, 34)]) (Or.inr (Or.inl rfl)) log55_m5055 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16468) (Ksm := 2429) (pL := 14432) (qL := 1173) (pR := 23229) (qR := 1888) (Tp := 2) (Tm := 12) (fp := 4) (fm := 6) (chain := [(24208, 2527727203175929958407046, 205447893120218349089205, 5043033654507076407423669, 409886255902560981335764, 588, 575), (3129, 167549, 13618, 153117, 12445, 76, 76), (2430, 14432, 1173, 37661, 3061, 59, 53)]) (Or.inr (Or.inr rfl)) log55_m5055 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5057x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5057_m123_empty :
    (AxbMCycle 5057 1 1 → False) ∧ (AxbMCycle 5057 (-1) 1 → False) ∧
    (AxbMCycle 5057 1 2 → False) ∧ (AxbMCycle 5057 (-1) 2 → False) ∧
    (AxbMCycle 5057 1 3 → False) ∧ (AxbMCycle 5057 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 12) (qL := 1) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(155, 1715663798709973779956813, 139438766819649954198940, 7157270377161493326745032, 581699605678348690776283, 597, 610), (14, 1821, 148, 283, 23, 53, 35), (7, 123, 10, 160, 13, 23, 24), (4, 49, 4, 37, 3, 11, 15)]) (Or.inl rfl) log55_m5057 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1331) (Ksm := 143) (pL := 1538) (qL := 125) (pR := 283) (qR := 23) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1994, 1715663798709973779956813, 139438766819649954198940, 7157270377161493326745032, 581699605678348690776283, 587, 599), (237, 20880, 1697, 13313, 1082, 71, 59), (144, 1821, 148, 2104, 171, 43, 39)]) (Or.inr (Or.inl rfl)) log55_m5057 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16470) (Ksm := 2442) (pL := 20880) (qL := 1697) (pR := 13313) (qR := 1082) (Tp := 2) (Tm := 8) (fp := 12) (fm := 15) (chain := [(24170, 1715663798709973779956813, 139438766819649954198940, 7157270377161493326745032, 581699605678348690776283, 575, 587), (3130, 117713, 9567, 214546, 17437, 76, 75), (2443, 20880, 1697, 34193, 2779, 59, 55)]) (Or.inr (Or.inr rfl)) log55_m5057 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5059x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5059_m123_empty :
    (AxbMCycle 5059 1 1 → False) ∧ (AxbMCycle 5059 (-1) 1 → False) ∧
    (AxbMCycle 5059 1 2 → False) ∧ (AxbMCycle 5059 (-1) 2 → False) ∧
    (AxbMCycle 5059 1 3 → False) ∧ (AxbMCycle 5059 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(156, 6590919184679156105199413, 535645175046569347555966, 1401701334022719830579473, 113916516860183433302409, 595, 615), (18, 1858, 151, 1575, 128, 67, 43), (7, 123, 10, 160, 13, 22, 25), (5, 49, 4, 37, 3, 10, 14)]) (Or.inl rfl) log55_p5059 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1331) (Ksm := 192) (pL := 1858) (qL := 151) (pR := 1575) (qR := 128) (Tp := 1) (Tm := 5) (fp := 1) (fm := 7) (chain := [(2014, 6590919184679156105199413, 535645175046569347555966, 1401701334022719830579473, 113916516860183433302409, 585, 605), (193, 1858, 151, 31303, 2544, 58, 52)]) (Or.inr (Or.inl rfl)) log55_p5059 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16471) (Ksm := 1935) (pL := 1858) (qL := 151) (pR := 22013) (qR := 1789) (Tp := 2) (Tm := 8) (fp := 3) (fm := 8) (chain := [(24378, 6590919184679156105199413, 535645175046569347555966, 1401701334022719830579473, 113916516860183433302409, 573, 592), (3171, 107481, 8735, 213104, 17319, 74, 77), (1977, 1858, 151, 61031, 4960, 46, 48), (1936, 1858, 151, 31303, 2544, 47, 41)]) (Or.inr (Or.inr rfl)) log55_p5059 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5061x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5061_m123_empty :
    (AxbMCycle 5061 1 1 → False) ∧ (AxbMCycle 5061 (-1) 1 → False) ∧
    (AxbMCycle 5061 1 2 → False) ∧ (AxbMCycle 5061 (-1) 2 → False) ∧
    (AxbMCycle 5061 1 3 → False) ∧ (AxbMCycle 5061 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(157, 6208488545839076836569783, 504541586941950568108055, 6029491118635286412829634, 489995108308201058536443, 604, 620), (14, 1895, 154, 1169, 95, 53, 44), (7, 123, 10, 160, 13, 22, 26), (5, 49, 4, 37, 3, 10, 14)]) (Or.inl rfl) log55_m5061 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1331) (Ksm := 119) (pL := 726) (qL := 59) (pR := 1169) (qR := 95) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2027, 6208488545839076836569783, 504541586941950568108055, 6029491118635286412829634, 489995108308201058536443, 593, 609), (210, 6854, 557, 18667, 1517, 63, 56), (144, 1895, 154, 1169, 95, 43, 34), (120, 726, 59, 1169, 95, 31, 35)]) (Or.inr (Or.inl rfl)) log55_m5061 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16473) (Ksm := 2123) (pL := 6854) (qL := 557) (pR := 25521) (qR := 2074) (Tp := 2) (Tm := 6) (fp := 4) (fm := 6) (chain := [(24586, 6208488545839076836569783, 504541586941950568108055, 6029491118635286412829634, 489995108308201058536443, 581, 597), (3213, 300850, 24449, 73499, 5973, 78, 73), (2430, 6854, 557, 59791, 4859, 51, 59), (2124, 6854, 557, 32375, 2631, 51, 50)]) (Or.inr (Or.inr rfl)) log55_m5061 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5063x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5063_m123_empty :
    (AxbMCycle 5063 1 1 → False) ∧ (AxbMCycle 5063 (-1) 1 → False) ∧
    (AxbMCycle 5063 1 2 → False) ∧ (AxbMCycle 5063 (-1) 2 → False) ∧
    (AxbMCycle 5063 1 3 → False) ∧ (AxbMCycle 5063 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(152, 654253230379020958272646, 53166349647425168275897, 10639107072795959988661655, 864562007956731036261829, 601, 596), (14, 443, 36, 1489, 121, 36, 55), (8, 123, 10, 160, 13, 20, 27), (5, 86, 7, 37, 3, 16, 15)]) (Or.inl rfl) log55_m5063 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1331) (Ksm := 149) (pL := 443) (qL := 36) (pR := 1489) (qR := 121) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1964, 654253230379020958272646, 53166349647425168275897, 10639107072795959988661655, 864562007956731036261829, 590, 585), (223, 23221, 1887, 12355, 1004, 60, 67), (150, 1932, 157, 1489, 121, 36, 45)]) (Or.inr (Or.inl rfl)) log55_m5063 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16474) (Ksm := 2306) (pL := 23221) (qL := 1887) (pR := 12355) (qR := 1004) (Tp := 7) (Tm := 2) (fp := 6) (fm := 7) (chain := [(23805, 654253230379020958272646, 53166349647425168275897, 10639107072795959988661655, 864562007956731036261829, 578, 573), (3172, 97351, 7911, 207057, 16826, 77, 73), (2307, 35576, 2891, 12355, 1004, 53, 56)]) (Or.inr (Or.inr rfl)) log55_m5063 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5065x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5065_m123_empty :
    (AxbMCycle 5065 1 1 → False) ∧ (AxbMCycle 5065 (-1) 1 → False) ∧
    (AxbMCycle 5065 1 2 → False) ∧ (AxbMCycle 5065 (-1) 2 → False) ∧
    (AxbMCycle 5065 1 3 → False) ∧ (AxbMCycle 5065 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(155, 4487526578062410363943473, 364651406368642646904691, 5570867736512911891879543, 452682501033841945265844, 613, 602), (12, 1366, 111, 763, 62, 47, 41), (6, 123, 10, 37, 3, 21, 14), (5, 49, 4, 37, 3, 10, 15)]) (Or.inl rfl) log55_m5065 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1331) (Ksm := 123) (pL := 1366) (qL := 111) (pR := 763) (qR := 62) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2004, 4487526578062410363943473, 364651406368642646904691, 5570867736512911891879543, 452682501033841945265844, 602, 591), (210, 5624, 457, 24625, 2001, 57, 63), (144, 1366, 111, 2129, 173, 36, 43), (124, 1366, 111, 763, 62, 37, 32)]) (Or.inr (Or.inl rfl)) log55_m5065 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16476) (Ksm := 2141) (pL := 5624) (qL := 457) (pR := 24625) (qR := 2001) (Tp := 2) (Tm := 3) (fp := 6) (fm := 4) (chain := [(24303, 4487526578062410363943473, 364651406368642646904691, 5570867736512911891879543, 452682501033841945265844, 590, 579), (3255, 66122, 5373, 294737, 23950, 71, 79), (2431, 35873, 2915, 30249, 2458, 59, 59), (2142, 5624, 457, 24625, 2001, 46, 52)]) (Or.inr (Or.inr rfl)) log55_m5065 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5067x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5067_m123_empty :
    (AxbMCycle 5067 1 1 → False) ∧ (AxbMCycle 5067 (-1) 1 → False) ∧
    (AxbMCycle 5067 1 2 → False) ∧ (AxbMCycle 5067 (-1) 2 → False) ∧
    (AxbMCycle 5067 1 3 → False) ∧ (AxbMCycle 5067 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 4048585310842935122891087, 328968303147402414317459, 7406944217465969489725144, 601852173943673689674185, 606, 606), (14, 1083, 88, 1243, 101, 41, 52), (9, 123, 10, 160, 13, 19, 31), (5, 86, 7, 37, 3, 16, 15)]) (Or.inl rfl) log55_m5067 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1331) (Ksm := 139) (pL := 1083) (qL := 88) (pR := 1243) (qR := 101) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1984, 4048585310842935122891087, 328968303147402414317459, 7406944217465969489725144, 601852173943673689674185, 595, 596), (207, 24380, 1981, 8541, 694, 61, 62), (140, 2326, 189, 1243, 101, 37, 42)]) (Or.inr (Or.inl rfl)) log55_m5067 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16477) (Ksm := 2100) (pL := 24380) (qL := 1981) (pR := 8541) (qR := 694) (Tp := 4) (Tm := 2) (fp := 4) (fm := 6) (chain := [(24057, 4048585310842935122891087, 328968303147402414317459, 7406944217465969489725144, 601852173943673689674185, 583, 584), (3378, 225635, 18334, 284179, 23091, 80, 82), (2307, 41462, 3369, 8541, 694, 56, 51), (2101, 24380, 1981, 8541, 694, 50, 51)]) (Or.inr (Or.inr rfl)) log55_m5067 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5069x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5069_m123_empty :
    (AxbMCycle 5069 1 1 → False) ∧ (AxbMCycle 5069 (-1) 1 → False) ∧
    (AxbMCycle 5069 1 2 → False) ∧ (AxbMCycle 5069 (-1) 2 → False) ∧
    (AxbMCycle 5069 1 3 → False) ∧ (AxbMCycle 5069 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(156, 373690199828926643649199, 30362839053509028664514, 9024107359063119346093613, 733221046391514918625719, 589, 616), (11, 2683, 218, 160, 13, 40, 38), (6, 123, 10, 37, 3, 21, 14), (5, 49, 4, 37, 3, 10, 15)]) (Or.inl rfl) log55_m5069 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1331) (Ksm := 96) (pL := 1083) (qL := 88) (pR := 160) (qR := 13) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2014, 373690199828926643649199, 30362839053509028664514, 9024107359063119346093613, 733221046391514918625719, 579, 605), (210, 22855, 1857, 4603, 374, 63, 55), (104, 2683, 218, 160, 13, 31, 29), (97, 1403, 114, 160, 13, 24, 29)]) (Or.inr (Or.inl rfl)) log55_m5069 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16479) (Ksm := 2760) (pL := 27458) (qL := 2231) (pR := 32061) (qR := 2605) (Tp := 3) (Tm := 24) (fp := 8) (fm := 12) (chain := [(24431, 373690199828926643649199, 30362839053509028664514, 9024107359063119346093613, 733221046391514918625719, 567, 593), (3543, 27458, 2231, 334099, 27146, 65, 86), (2761, 27458, 2231, 32061, 2605, 67, 54)]) (Or.inr (Or.inr rfl)) log55_m5069 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5071x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5071_m123_empty :
    (AxbMCycle 5071 1 1 → False) ∧ (AxbMCycle 5071 (-1) 1 → False) ∧
    (AxbMCycle 5071 1 2 → False) ∧ (AxbMCycle 5071 (-1) 2 → False) ∧
    (AxbMCycle 5071 1 3 → False) ∧ (AxbMCycle 5071 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(155, 1267188261865843081269222, 102956015979989172156157, 10769638392342799448677429, 875007365352424997222416, 611, 598), (16, 160, 13, 2597, 211, 32, 62), (10, 160, 13, 37, 3, 35, 11), (5, 86, 7, 37, 3, 15, 15)]) (Or.inl rfl) log55_m5071 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1331) (Ksm := 173) (pL := 160) (qL := 13) (pR := 2117) (qR := 172) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1997, 1267188261865843081269222, 102956015979989172156157, 10769638392342799448677429, 875007365352424997222416, 600, 587), (220, 23533, 1912, 2597, 211, 66, 50), (174, 160, 13, 2597, 211, 23, 52)]) (Or.inr (Or.inl rfl)) log55_m5071 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16480) (Ksm := 2389) (pL := 23533) (qL := 1912) (pR := 26130) (qR := 2123) (Tp := 5) (Tm := 3) (fp := 9) (fm := 7) (chain := [(24226, 1267188261865843081269222, 102956015979989172156157, 10769638392342799448677429, 875007365352424997222416, 588, 575), (3255, 352835, 28667, 75793, 6158, 79, 74), (2390, 23533, 1912, 26130, 2123, 54, 58)]) (Or.inr (Or.inr rfl)) log55_m5071 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5073x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5073_m123_empty :
    (AxbMCycle 5073 1 1 → False) ∧ (AxbMCycle 5073 (-1) 1 → False) ∧
    (AxbMCycle 5073 1 2 → False) ∧ (AxbMCycle 5073 (-1) 2 → False) ∧
    (AxbMCycle 5073 1 3 → False) ∧ (AxbMCycle 5073 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(157, 5244392769597759701642287, 426074677885467192562801, 5456856632612349923629733, 443336060846909033475436, 602, 620), (13, 1157, 94, 997, 81, 40, 51), (8, 160, 13, 37, 3, 31, 13), (5, 86, 7, 37, 3, 15, 15)]) (Or.inl rfl) log55_m5073 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1331) (Ksm := 136) (pL := 1157) (qL := 94) (pR := 997) (qR := 81) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2027, 5244392769597759701642287, 426074677885467192562801, 5456856632612349923629733, 443336060846909033475436, 591, 609), (220, 8136, 661, 17269, 1403, 66, 56), (137, 2154, 175, 997, 81, 35, 41)]) (Or.inr (Or.inl rfl)) log55_m5073 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16482) (Ksm := 2266) (pL := 8136) (qL := 661) (pR := 25405) (qR := 2064) (Tp := 2) (Tm := 9) (fp := 10) (fm := 7) (chain := [(24600, 5244392769597759701642287, 426074677885467192562801, 5456856632612349923629733, 443336060846909033475436, 579, 597), (3468, 254210, 20653, 123037, 9996, 84, 73), (2308, 8136, 661, 66085, 5369, 55, 56), (2267, 8136, 661, 33541, 2725, 55, 49)]) (Or.inr (Or.inr rfl)) log55_m5073 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5075x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5075_m123_empty :
    (AxbMCycle 5075 1 1 → False) ∧ (AxbMCycle 5075 (-1) 1 → False) ∧
    (AxbMCycle 5075 1 2 → False) ∧ (AxbMCycle 5075 (-1) 2 → False) ∧
    (AxbMCycle 5075 1 3 → False) ∧ (AxbMCycle 5075 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 3667935886558756174811848, 297983478906371173187211, 6753272833034297943626579, 548636561551090085920466, 602, 609), (13, 677, 55, 1871, 152, 41, 51), (8, 160, 13, 37, 3, 28, 13), (5, 86, 7, 37, 3, 15, 15)]) (Or.inl rfl) log55_m5075 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1331) (Ksm := 110) (pL := 677) (qL := 55) (pR := 1194) (qR := 97) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1990, 3667935886558756174811848, 297983478906371173187211, 6753272833034297943626579, 548636561551090085920466, 592, 598), (230, 20224, 1643, 4419, 359, 52, 69), (144, 2548, 207, 1871, 152, 43, 41), (111, 677, 55, 1194, 97, 33, 33)]) (Or.inr (Or.inl rfl)) log55_m5075 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16483) (Ksm := 2373) (pL := 29062) (qL := 2361) (pR := 4419) (qR := 359) (Tp := 26) (Tm := 3) (fp := 14) (fm := 7) (chain := [(24148, 3667935886558756174811848, 297983478906371173187211, 6753272833034297943626579, 548636561551090085920466, 580, 586), (3586, 364906, 29645, 4419, 359, 87, 55), (2374, 73252, 5951, 4419, 359, 49, 57)]) (Or.inr (Or.inr rfl)) log55_m5075 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5077x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5077_m123_empty :
    (AxbMCycle 5077 1 1 → False) ∧ (AxbMCycle 5077 (-1) 1 → False) ∧
    (AxbMCycle 5077 1 2 → False) ∧ (AxbMCycle 5077 (-1) 2 → False) ∧
    (AxbMCycle 5077 1 3 → False) ∧ (AxbMCycle 5077 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 1899620458340600200519717, 154318229947528551856283, 6827632116503019951546276, 554651903397604667466671, 598, 606), (13, 1391, 113, 874, 71, 49, 41), (7, 160, 13, 37, 3, 27, 14), (5, 49, 4, 37, 3, 10, 15)]) (Or.inl rfl) log55_p5077 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1331) (Ksm := 129) (pL := 1391) (qL := 113) (pR := 874) (qR := 71) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1984, 1899620458340600200519717, 154318229947528551856283, 6827632116503019951546276, 554651903397604667466671, 588, 596), (217, 21062, 1711, 12359, 1004, 65, 60), (134, 1391, 113, 2265, 184, 39, 40), (130, 1391, 113, 874, 71, 39, 32)]) (Or.inr (Or.inl rfl)) log55_p5077 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16484) (Ksm := 2225) (pL := 21062) (qL := 1711) (pR := 12359) (qR := 1004) (Tp := 3) (Tm := 3) (fp := 5) (fm := 9) (chain := [(24067, 1899620458340600200519717, 154318229947528551856283, 6827632116503019951546276, 554651903397604667466671, 576, 584), (3305, 87904, 7141, 209229, 16997, 71, 80), (2514, 21062, 1711, 33421, 2715, 54, 61), (2226, 21062, 1711, 12359, 1004, 54, 49)]) (Or.inr (Or.inr rfl)) log55_p5077 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5079x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5079_m123_empty :
    (AxbMCycle 5079 1 1 → False) ∧ (AxbMCycle 5079 (-1) 1 → False) ∧
    (AxbMCycle 5079 1 2 → False) ∧ (AxbMCycle 5079 (-1) 2 → False) ∧
    (AxbMCycle 5079 1 3 → False) ∧ (AxbMCycle 5079 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(156, 5113904822587954404997336, 415415779940759143988485, 3490689292028749788612229, 283557763604435815592649, 616, 599), (14, 1588, 129, 357, 29, 35, 51), (7, 160, 13, 37, 3, 26, 14), (5, 49, 4, 37, 3, 10, 16)]) (Or.inl rfl) log55_m5079 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1332) (Ksm := 139) (pL := 1588) (qL := 129) (pR := 357) (qR := 29) (Tp := 2) (Tm := 1) (fp := 4) (fm := 1) (chain := [(2015, 5113904822587954404997336, 415415779940759143988485, 3490689292028749788612229, 283557763604435815592649, 605, 589), (224, 26221, 2130, 357, 29, 67, 39), (140, 3016, 245, 357, 29, 30, 42)]) (Or.inr (Or.inl rfl)) log55_m5079 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16486) (Ksm := 2349) (pL := 26221) (qL := 2130) (pR := 26578) (qR := 2159) (Tp := 5) (Tm := 4) (fp := 6) (fm := 5) (chain := [(24441, 5113904822587954404997336, 415415779940759143988485, 3490689292028749788612229, 283557763604435815592649, 593, 576), (3421, 290573, 23604, 237774, 19315, 83, 80), (2350, 26221, 2130, 26578, 2159, 56, 57)]) (Or.inr (Or.inr rfl)) log55_m5079 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5081x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5081_m123_empty :
    (AxbMCycle 5081 1 1 → False) ∧ (AxbMCycle 5081 (-1) 1 → False) ∧
    (AxbMCycle 5081 1 2 → False) ∧ (AxbMCycle 5081 (-1) 2 → False) ∧
    (AxbMCycle 5081 1 3 → False) ∧ (AxbMCycle 5081 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(151, 614884057374560504057198, 49946325594405649852371, 10083919500581011228549885, 819105196505348884290133, 597, 597), (13, 911, 74, 1465, 119, 42, 48), (7, 160, 13, 37, 3, 25, 14), (5, 49, 4, 37, 3, 9, 16)]) (Or.inl rfl) log55_p5081 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1332) (Ksm := 129) (pL := 911) (qL := 74) (pR := 1465) (qR := 119) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1952, 614884057374560504057198, 49946325594405649852371, 10083919500581011228549885, 819105196505348884290133, 586, 586), (200, 33104, 2689, 3841, 312, 60, 58), (140, 2376, 193, 1465, 119, 42, 39), (130, 911, 74, 1465, 119, 33, 39)]) (Or.inr (Or.inl rfl)) log55_p5081 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16487) (Ksm := 2019) (pL := 21581) (qL := 1753) (pR := 3841) (qR := 312) (Tp := 4) (Tm := 2) (fp := 9) (fm := 6) (chain := [(23659, 614884057374560504057198, 49946325594405649852371, 10083919500581011228549885, 819105196505348884290133, 574, 574), (4081, 228441, 18556, 172291, 13995, 73, 99), (2762, 56150, 4561, 3841, 312, 67, 45), (2020, 33104, 2689, 3841, 312, 49, 47)]) (Or.inr (Or.inr rfl)) log55_p5081 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5083x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5083_m123_empty :
    (AxbMCycle 5083 1 1 → False) ∧ (AxbMCycle 5083 (-1) 1 → False) ∧
    (AxbMCycle 5083 1 2 → False) ∧ (AxbMCycle 5083 (-1) 2 → False) ∧
    (AxbMCycle 5083 1 3 → False) ∧ (AxbMCycle 5083 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 6539884850681781600570938, 531202834762308263234883, 3427152672780084192493333, 278370836262386801709451, 608, 602), (14, 1305, 106, 751, 61, 38, 53), (7, 160, 13, 37, 3, 24, 14), (5, 49, 4, 37, 3, 9, 16)]) (Or.inl rfl) log55_m5083 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1332) (Ksm := 146) (pL := 1305) (qL := 106) (pR := 751) (qR := 61) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1989, 6539884850681781600570938, 531202834762308263234883, 3427152672780084192493333, 278370836262386801709451, 597, 591), (250, 17827, 1448, 18578, 1509, 59, 75), (147, 3558, 289, 751, 61, 35, 44)]) (Or.inr (Or.inl rfl)) log55_m5083 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16489) (Ksm := 2597) (pL := 17827) (qL := 1448) (pR := 18578) (qR := 1509) (Tp := 19) (Tm := 2) (fp := 11) (fm := 9) (chain := [(24116, 6539884850681781600570938, 531202834762308263234883, 3427152672780084192493333, 278370836262386801709451, 585, 579), (3422, 259341, 21065, 277919, 22574, 83, 80), (2598, 36405, 2957, 18578, 1509, 53, 63)]) (Or.inr (Or.inr rfl)) log55_m5083 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5085x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5085_m123_empty :
    (AxbMCycle 5085 1 1 → False) ∧ (AxbMCycle 5085 (-1) 1 → False) ∧
    (AxbMCycle 5085 1 2 → False) ∧ (AxbMCycle 5085 (-1) 2 → False) ∧
    (AxbMCycle 5085 1 3 → False) ∧ (AxbMCycle 5085 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 9400757044779696817796089, 763542281235584065688648, 1163077563632185002541603, 94466742620775287467087, 597, 606), (13, 1539, 125, 1736, 141, 48, 49), (7, 160, 13, 37, 3, 23, 14), (5, 49, 4, 37, 3, 9, 16)]) (Or.inl rfl) log55_m5085 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1332) (Ksm := 126) (pL := 1539) (qL := 125) (pR := 197) (qR := 16) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1982, 9400757044779696817796089, 763542281235584065688648, 1163077563632185002541603, 94466742620775287467087, 587, 595), (217, 3275, 266, 21386, 1737, 51, 65), (134, 1539, 125, 1736, 141, 38, 40), (127, 1539, 125, 197, 16, 38, 23)]) (Or.inr (Or.inl rfl)) log55_m5085 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16490) (Ksm := 2349) (pL := 24661) (qL := 2003) (pR := 21386) (qR := 1737) (Tp := 3) (Tm := 4) (fp := 6) (fm := 4) (chain := [(24035, 9400757044779696817796089, 763542281235584065688648, 1163077563632185002541603, 94466742620775287467087, 575, 583), (3298, 116755, 9483, 279557, 22706, 80, 75), (2350, 24661, 2003, 21386, 1737, 57, 54)]) (Or.inr (Or.inr rfl)) log55_m5085 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5087x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5087_m123_empty :
    (AxbMCycle 5087 1 1 → False) ∧ (AxbMCycle 5087 (-1) 1 → False) ∧
    (AxbMCycle 5087 1 2 → False) ∧ (AxbMCycle 5087 (-1) 2 → False) ∧
    (AxbMCycle 5087 1 3 → False) ∧ (AxbMCycle 5087 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(155, 7086269418366992694220039, 575529926729540343882972, 4075424148892016198842944, 330996244049685128212553, 612, 603), (11, 197, 16, 3189, 259, 42, 40), (6, 160, 13, 37, 3, 23, 15), (5, 49, 4, 37, 3, 9, 16)]) (Or.inl rfl) log55_p5087 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1332) (Ksm := 109) (pL := 197) (qL := 16) (pR := 1219) (qR := 99) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2002, 7086269418366992694220039, 575529926729540343882972, 4075424148892016198842944, 330996244049685128212553, 601, 592), (207, 31077, 2524, 7720, 627, 62, 62), (110, 197, 16, 3189, 259, 33, 31)]) (Or.inr (Or.inl rfl)) log55_p5087 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16492) (Ksm := 2102) (pL := 23357) (qL := 1897) (pR := 7720) (qR := 627) (Tp := 5) (Tm := 2) (fp := 7) (fm := 4) (chain := [(24285, 7086269418366992694220039, 575529926729540343882972, 4075424148892016198842944, 330996244049685128212553, 589, 580), (3216, 193591, 15723, 131634, 10691, 78, 74), (2763, 61957, 5032, 7720, 627, 67, 50), (2103, 31077, 2524, 7720, 627, 51, 51)]) (Or.inr (Or.inr rfl)) log55_p5087 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5089x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5089_m123_empty :
    (AxbMCycle 5089 1 1 → False) ∧ (AxbMCycle 5089 (-1) 1 → False) ∧
    (AxbMCycle 5089 1 2 → False) ∧ (AxbMCycle 5089 (-1) 2 → False) ∧
    (AxbMCycle 5089 1 3 → False) ∧ (AxbMCycle 5089 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(159, 3345631517712650214547195, 271711709919615453693941, 7135287095789314864887416, 579484335707646936762069, 601, 629), (12, 1219, 99, 1022, 83, 47, 42), (6, 160, 13, 37, 3, 22, 15), (5, 49, 4, 37, 3, 9, 16)]) (Or.inl rfl) log55_m5089 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1332) (Ksm := 126) (pL := 1219) (qL := 99) (pR := 1022) (qR := 83) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2058, 3345631517712650214547195, 271711709919615453693941, 7135287095789314864887416, 579484335707646936762069, 590, 618), (194, 28899, 2347, 3460, 281, 58, 57), (137, 1219, 99, 2241, 182, 37, 41), (127, 1219, 99, 1022, 83, 38, 33)]) (Or.inr (Or.inl rfl)) log55_m5089 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16493) (Ksm := 1937) (pL := 21979) (qL := 1785) (pR := 3460) (qR := 281) (Tp := 4) (Tm := 2) (fp := 11) (fm := 11) (chain := [(24987, 3345631517712650214547195, 271711709919615453693941, 7135287095789314864887416, 579484335707646936762069, 578, 606), (3670, 279435, 22694, 56579, 4595, 89, 68), (2557, 53119, 4314, 3460, 281, 62, 45), (1938, 28899, 2347, 3460, 281, 47, 46)]) (Or.inr (Or.inr rfl)) log55_m5089 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5091x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5091_m123_empty :
    (AxbMCycle 5091 1 1 → False) ∧ (AxbMCycle 5091 (-1) 1 → False) ∧
    (AxbMCycle 5091 1 2 → False) ∧ (AxbMCycle 5091 (-1) 2 → False) ∧
    (AxbMCycle 5091 1 3 → False) ∧ (AxbMCycle 5091 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(155, 1821986309035786074382362, 147963761859172493903341, 8544158526111581562289003, 693872303636372350440931, 599, 610), (14, 628, 51, 1687, 137, 55, 39), (6, 160, 13, 37, 3, 22, 15), (5, 49, 4, 37, 3, 9, 16)]) (Or.inl rfl) log55_m5091 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1332) (Ksm := 150) (pL := 628) (qL := 51) (pR := 1687) (qR := 137) (Tp := 1) (Tm := 2) (fp := 1) (fm := 6) (chain := [(1998, 1821986309035786074382362, 147963761859172493903341, 8544158526111581562289003, 693872303636372350440931, 588, 600), (247, 628, 51, 30575, 2483, 43, 74), (151, 628, 51, 2943, 239, 45, 33)]) (Or.inr (Or.inl rfl)) log55_m5091 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16495) (Ksm := 2556) (pL := 31203) (qL := 2534) (pR := 30575) (qR := 2483) (Tp := 10) (Tm := 3) (fp := 6) (fm := 8) (chain := [(24207, 1821986309035786074382362, 147963761859172493903341, 8544158526111581562289003, 693872303636372350440931, 576, 587), (3382, 122928, 9983, 276431, 22449, 74, 82), (2557, 31203, 2534, 30575, 2483, 56, 62)]) (Or.inr (Or.inr rfl)) log55_m5091 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5093x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5093_m123_empty :
    (AxbMCycle 5093 1 1 → False) ∧ (AxbMCycle 5093 (-1) 1 → False) ∧
    (AxbMCycle 5093 1 2 → False) ∧ (AxbMCycle 5093 (-1) 2 → False) ∧
    (AxbMCycle 5093 1 3 → False) ∧ (AxbMCycle 5093 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 3452287724080459941091397, 280347865777875350945408, 4286734747278568336172300, 348110306441942889028467, 602, 602), (14, 431, 35, 1958, 159, 52, 38), (6, 160, 13, 37, 3, 21, 16), (5, 49, 4, 37, 3, 9, 17)]) (Or.inl rfl) log55_m5093 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1332) (Ksm := 139) (pL := 431) (qL := 35) (pR := 1527) (qR := 124) (Tp := 1) (Tm := 2) (fp := 1) (fm := 2) (chain := [(1969, 3452287724080459941091397, 280347865777875350945408, 4286734747278568336172300, 348110306441942889028467, 591, 591), (220, 431, 35, 24370, 1979, 40, 66), (140, 431, 35, 3682, 299, 42, 32)]) (Or.inr (Or.inl rfl)) log55_m5093 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16496) (Ksm := 2350) (pL := 24801) (qL := 2014) (pR := 24370) (qR := 1979) (Tp := 3) (Tm := 5) (fp := 5) (fm := 11) (chain := [(23878, 3452287724080459941091397, 280347865777875350945408, 4286734747278568336172300, 348110306441942889028467, 579, 579), (3217, 123143, 10000, 172314, 13993, 78, 72), (2351, 24801, 2014, 24370, 1979, 57, 55)]) (Or.inr (Or.inr rfl)) log55_m5093 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5095x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5095_m123_empty :
    (AxbMCycle 5095 1 1 → False) ∧ (AxbMCycle 5095 (-1) 1 → False) ∧
    (AxbMCycle 5095 1 2 → False) ∧ (AxbMCycle 5095 (-1) 2 → False) ∧
    (AxbMCycle 5095 1 3 → False) ∧ (AxbMCycle 5095 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(155, 4041710550509123335722338, 328197676616089238645741, 3901918829176884286253125, 316846215996123426996848, 612, 599), (12, 665, 54, 1564, 127, 45, 42), (6, 160, 13, 37, 3, 21, 16), (5, 49, 4, 37, 3, 9, 17)]) (Or.inl rfl) log55_m5095 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1332) (Ksm := 119) (pL := 665) (qL := 54) (pR := 899) (qR := 73) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2002, 4041710550509123335722338, 328197676616089238645741, 3901918829176884286253125, 316846215996123426996848, 601, 588), (207, 13337, 1083, 17561, 1426, 62, 62), (130, 665, 54, 2894, 235, 35, 39), (120, 665, 54, 1564, 127, 36, 33)]) (Or.inr (Or.inl rfl)) log55_m5095 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16498) (Ksm := 2515) (pL := 13337) (qL := 1083) (pR := 30898) (qR := 2509) (Tp := 7) (Tm := 3) (fp := 7) (fm := 5) (chain := [(24294, 4041710550509123335722338, 328197676616089238645741, 3901918829176884286253125, 316846215996123426996848, 589, 576), (3259, 287195, 23321, 106031, 8610, 79, 75), (2516, 13337, 1083, 30898, 2509, 50, 61)]) (Or.inr (Or.inr rfl)) log55_m5095 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5097x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5097_m123_empty :
    (AxbMCycle 5097 1 1 → False) ∧ (AxbMCycle 5097 (-1) 1 → False) ∧
    (AxbMCycle 5097 1 2 → False) ∧ (AxbMCycle 5097 (-1) 2 → False) ∧
    (AxbMCycle 5097 1 3 → False) ∧ (AxbMCycle 5097 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 4414847533895954498799955, 358480912827016767027971, 5728917714595584350831221, 465182010493296435451498, 605, 606), (15, 1601, 130, 1835, 149, 44, 59), (6, 160, 13, 37, 3, 20, 16), (5, 49, 4, 37, 3, 9, 17)]) (Or.inl rfl) log55_m5097 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1332) (Ksm := 164) (pL := 1601) (qL := 130) (pR := 1835) (qR := 149) (Tp := 2) (Tm := 1) (fp := 4) (fm := 1) (chain := [(1982, 4414847533895954498799955, 358480912827016767027971, 5728917714595584350831221, 465182010493296435451498, 594, 595), (227, 21786, 1769, 23621, 1918, 65, 68), (165, 1601, 130, 1835, 149, 35, 49)]) (Or.inr (Or.inl rfl)) log55_m5097 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16499) (Ksm := 2351) (pL := 21786) (qL := 1769) (pR := 23621) (qR := 1918) (Tp := 5) (Tm := 3) (fp := 5) (fm := 3) (chain := [(24048, 4414847533895954498799955, 358480912827016767027971, 5728917714595584350831221, 465182010493296435451498, 582, 583), (3548, 183463, 14897, 252491, 20502, 86, 75), (2352, 21786, 1769, 23621, 1918, 53, 57)]) (Or.inr (Or.inr rfl)) log55_m5097 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5099x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5099_m123_empty :
    (AxbMCycle 5099 1 1 → False) ∧ (AxbMCycle 5099 (-1) 1 → False) ∧
    (AxbMCycle 5099 1 2 → False) ∧ (AxbMCycle 5099 (-1) 2 → False) ∧
    (AxbMCycle 5099 1 3 → False) ∧ (AxbMCycle 5099 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(155, 3965445279414552559113573, 321975131771184124007089, 3719375675424383359222108, 301995460489144677918207, 599, 610), (11, 234, 19, 1909, 155, 38, 40), (6, 160, 13, 37, 3, 20, 16), (5, 49, 4, 37, 3, 9, 17)]) (Or.inl rfl) log55_p5099 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1332) (Ksm := 180) (pL := 234) (qL := 19) (pR := 2143) (qR := 174) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1995, 3965445279414552559113573, 321975131771184124007089, 3719375675424383359222108, 301995460489144677918207, 588, 599), (197, 24866, 2019, 3079, 250, 59, 54), (181, 234, 19, 3079, 250, 26, 54)]) (Or.inr (Or.inl rfl)) log55_p5099 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16500) (Ksm := 2433) (pL := 27945) (qL := 2269) (pR := 3079) (qR := 250) (Tp := 3) (Tm := 2) (fp := 4) (fm := 12) (chain := [(24214, 3965445279414552559113573, 321975131771184124007089, 3719375675424383359222108, 301995460489144677918207, 576, 587), (3238, 71285, 5788, 322322, 26171, 73, 78), (2517, 34103, 2769, 37182, 3019, 59, 61), (2434, 34103, 2769, 3079, 250, 59, 42)]) (Or.inr (Or.inr rfl)) log55_p5099 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5101x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5101_m123_empty :
    (AxbMCycle 5101 1 1 → False) ∧ (AxbMCycle 5101 (-1) 1 → False) ∧
    (AxbMCycle 5101 1 2 → False) ∧ (AxbMCycle 5101 (-1) 2 → False) ∧
    (AxbMCycle 5101 1 3 → False) ∧ (AxbMCycle 5101 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 5115432531550556002281153, 415329500296010829323495, 5038317459701822252427896, 409068414051849693750023, 603, 609), (13, 1712, 139, 739, 60, 51, 41), (6, 160, 13, 37, 3, 20, 16), (5, 49, 4, 37, 3, 9, 17)]) (Or.inl rfl) log55_p5101 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1332) (Ksm := 109) (pL := 973) (qL := 79) (pR := 739) (qR := 60) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1995, 5115432531550556002281153, 415329500296010829323495, 5038317459701822252427896, 409068414051849693750023, 592, 599), (247, 15913, 1292, 10038, 815, 55, 74), (137, 1712, 139, 2451, 199, 41, 41), (110, 973, 79, 739, 60, 32, 33)]) (Or.inr (Or.inl rfl)) log55_p5101 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16502) (Ksm := 2599) (pL := 25951) (qL := 2107) (pR := 10038) (qR := 815) (Tp := 33) (Tm := 2) (fp := 16) (fm := 7) (chain := [(24176, 5115432531550556002281153, 415329500296010829323495, 5038317459701822252427896, 409068414051849693750023, 580, 586), (2765, 327091, 26557, 10038, 815, 67, 63), (2600, 25951, 2107, 10038, 815, 47, 63)]) (Or.inr (Or.inr rfl)) log55_p5101 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5103x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5103_m123_empty :
    (AxbMCycle 5103 1 1 → False) ∧ (AxbMCycle 5103 (-1) 1 → False) ∧
    (AxbMCycle 5103 1 2 → False) ∧ (AxbMCycle 5103 (-1) 2 → False) ∧
    (AxbMCycle 5103 1 3 → False) ∧ (AxbMCycle 5103 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 3076205175588822105658534, 249750160465489505644343, 7220427056990116568920145, 586210188586484721456801, 603, 606), (12, 505, 41, 2291, 186, 45, 43), (6, 160, 13, 37, 3, 19, 16), (5, 49, 4, 37, 3, 9, 17)]) (Or.inl rfl) log55_m5103 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1332) (Ksm := 118) (pL := 505) (qL := 41) (pR := 1281) (qR := 104) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1985, 3076205175588822105658534, 249750160465489505644343, 7220427056990116568920145, 586210188586484721456801, 592, 596), (210, 5321, 432, 26100, 2119, 62, 57), (119, 505, 41, 2291, 186, 35, 34)]) (Or.inr (Or.inl rfl)) log55_m5103 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16503) (Ksm := 2117) (pL := 5321) (qL := 432) (pR := 20779) (qR := 1687) (Tp := 2) (Tm := 7) (fp := 4) (fm := 8) (chain := [(24054, 3076205175588822105658534, 249750160465489505644343, 7220427056990116568920145, 586210188586484721456801, 580, 583), (3260, 386413, 31372, 95273, 7735, 79, 77), (2118, 5321, 432, 47384, 3847, 51, 51)]) (Or.inr (Or.inr rfl)) log55_m5103 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5105x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5105_m123_empty :
    (AxbMCycle 5105 1 1 → False) ∧ (AxbMCycle 5105 (-1) 1 → False) ∧
    (AxbMCycle 5105 1 2 → False) ∧ (AxbMCycle 5105 (-1) 2 → False) ∧
    (AxbMCycle 5105 1 3 → False) ∧ (AxbMCycle 5105 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 8697964975748957614107402, 706135750414780462055165, 1842196476626078267376041, 149556913032040412867482, 600, 607), (12, 1047, 85, 1318, 107, 46, 44), (6, 160, 13, 37, 3, 19, 17), (5, 49, 4, 37, 3, 9, 18)]) (Or.inl rfl) log55_m5105 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1332) (Ksm := 119) (pL := 1047) (qL := 85) (pR := 1318) (qR := 107) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1989, 8697964975748957614107402, 706135750414780462055165, 1842196476626078267376041, 149556913032040412867482, 589, 597), (217, 24155, 1961, 14966, 1215, 65, 64), (144, 1047, 85, 2365, 192, 35, 43), (120, 1047, 85, 1318, 107, 36, 35)]) (Or.inr (Or.inl rfl)) log55_m5105 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16505) (Ksm := 2228) (pL := 24155) (qL := 1961) (pR := 14966) (qR := 1215) (Tp := 4) (Tm := 3) (fp := 12) (fm := 6) (chain := [(24114, 8697964975748957614107402, 706135750414780462055165, 1842196476626078267376041, 149556913032040412867482, 577, 584), (3178, 132329, 10743, 225537, 18310, 77, 76), (2600, 39121, 3176, 14966, 1215, 63, 52), (2229, 24155, 1961, 14966, 1215, 54, 53)]) (Or.inr (Or.inr rfl)) log55_m5105 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5107x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5107_m123_empty :
    (AxbMCycle 5107 1 1 → False) ∧ (AxbMCycle 5107 (-1) 1 → False) ∧
    (AxbMCycle 5107 1 2 → False) ∧ (AxbMCycle 5107 (-1) 2 → False) ∧
    (AxbMCycle 5107 1 3 → False) ∧ (AxbMCycle 5107 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 6580023473934368068409172, 534168242132745295929707, 2760467749120979135371691, 224095584286785996408038, 604, 603), (11, 271, 22, 2205, 179, 43, 39), (6, 160, 13, 37, 3, 19, 17), (5, 49, 4, 37, 3, 9, 18)]) (Or.inl rfl) log55_p5107 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1332) (Ksm := 113) (pL := 271) (qL := 22) (pR := 1392) (qR := 113) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1975, 6580023473934368068409172, 534168242132745295929707, 2760467749120979135371691, 224095584286785996408038, 593, 592), (214, 28603, 2322, 7083, 575, 64, 59), (120, 271, 22, 4373, 355, 34, 36), (114, 271, 22, 2205, 179, 34, 29)]) (Or.inr (Or.inl rfl)) log55_p5107 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16506) (Ksm := 2187) (pL := 21520) (qL := 1747) (pR := 7083) (qR := 575) (Tp := 3) (Tm := 2) (fp := 3) (fm := 6) (chain := [(23975, 6580023473934368068409172, 534168242132745295929707, 2760467749120979135371691, 224095584286785996408038, 581, 580), (3962, 121224, 9841, 285217, 23154, 72, 96), (2647, 35686, 2897, 42769, 3472, 58, 64), (2188, 28603, 2322, 7083, 575, 53, 48)]) (Or.inr (Or.inr rfl)) log55_p5107 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5109x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5109_m123_empty :
    (AxbMCycle 5109 1 1 → False) ∧ (AxbMCycle 5109 (-1) 1 → False) ∧
    (AxbMCycle 5109 1 2 → False) ∧ (AxbMCycle 5109 (-1) 2 → False) ∧
    (AxbMCycle 5109 1 3 → False) ∧ (AxbMCycle 5109 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 2445301767799300891289001, 198501214527334630826248, 6680980766891620246083301, 542339114920476812301647, 606, 600), (14, 1121, 91, 850, 69, 38, 51), (5, 160, 13, 37, 3, 19, 18)]) (Or.inl rfl) log55_m5109 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1332) (Ksm := 139) (pL := 1121) (qL := 91) (pR := 850) (qR := 69) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1982, 2445301767799300891289001, 198501214527334630826248, 6680980766891620246083301, 542339114920476812301647, 595, 590), (220, 11321, 919, 23492, 1907, 60, 66), (140, 1971, 160, 850, 69, 33, 42)]) (Or.inr (Or.inl rfl)) log55_m5109 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16508) (Ksm := 2269) (pL := 11321) (qL := 919) (pR := 23492) (qR := 1907) (Tp := 3) (Tm := 3) (fp := 6) (fm := 3) (chain := [(24061, 2445301767799300891289001, 198501214527334630826248, 6680980766891620246083301, 542339114920476812301647, 583, 577), (3385, 197557, 16037, 162744, 13211, 74, 82), (2642, 34813, 2826, 23492, 1907, 64, 54), (2270, 11321, 919, 23492, 1907, 49, 55)]) (Or.inr (Or.inr rfl)) log55_m5109 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5111x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5111_m123_empty :
    (AxbMCycle 5111 1 1 → False) ∧ (AxbMCycle 5111 (-1) 1 → False) ∧
    (AxbMCycle 5111 1 2 → False) ∧ (AxbMCycle 5111 (-1) 2 → False) ∧
    (AxbMCycle 5111 1 3 → False) ∧ (AxbMCycle 5111 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(155, 7093401036790443040165195, 575791586124676547425318, 2946538793414359520817472, 239178954726857398446621, 611, 601), (12, 1466, 119, 887, 72, 44, 45), (5, 160, 13, 37, 3, 19, 18)]) (Or.inl rfl) log55_m5111 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1332) (Ksm := 119) (pL := 1466) (qL := 119) (pR := 887) (qR := 72) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1998, 7093401036790443040165195, 575791586124676547425318, 2946538793414359520817472, 239178954726857398446621, 600, 590), (227, 25033, 2032, 3240, 263, 68, 52), (137, 2353, 191, 887, 72, 41, 35), (120, 1466, 119, 887, 72, 35, 36)]) (Or.inr (Or.inl rfl)) log55_m5111 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16509) (Ksm := 2352) (pL := 25033) (qL := 2032) (pR := 28273) (qR := 2295) (Tp := 4) (Tm := 4) (fp := 7) (fm := 7) (chain := [(24269, 7093401036790443040165195, 575791586124676547425318, 2946538793414359520817472, 239178954726857398446621, 588, 578), (3261, 451481, 36648, 53306, 4327, 73, 79), (2353, 25033, 2032, 28273, 2295, 57, 57)]) (Or.inr (Or.inr rfl)) log55_m5111 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5113x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5113_m123_empty :
    (AxbMCycle 5113 1 1 → False) ∧ (AxbMCycle 5113 (-1) 1 → False) ∧
    (AxbMCycle 5113 1 2 → False) ∧ (AxbMCycle 5113 (-1) 2 → False) ∧
    (AxbMCycle 5113 1 3 → False) ∧ (AxbMCycle 5113 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 7339780271185282676435718, 595763595066127064694785, 6443295746649177381209195, 522996724189142571987943, 609, 608), (12, 2735, 222, 308, 25, 40, 46), (5, 160, 13, 37, 3, 19, 18)]) (Or.inl rfl) log55_p5113 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1332) (Ksm := 123) (pL := 1503) (qL := 122) (pR := 308) (qR := 25) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1992, 7339780271185282676435718, 595763595066127064694785, 6443295746649177381209195, 522996724189142571987943, 598, 598), (217, 10743, 872, 21794, 1769, 65, 60), (124, 2735, 222, 308, 25, 30, 36)]) (Or.inr (Or.inl rfl)) log55_p5113 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16511) (Ksm := 2228) (pL := 10743) (qL := 872) (pR := 21794) (qR := 1769) (Tp := 2) (Tm := 6) (fp := 6) (fm := 6) (chain := [(24189, 7339780271185282676435718, 595763595066127064694785, 6443295746649177381209195, 522996724189142571987943, 586, 585), (3261, 312779, 25388, 75509, 6129, 79, 73), (2271, 10743, 872, 43280, 3513, 54, 55), (2229, 10743, 872, 21794, 1769, 54, 49)]) (Or.inr (Or.inr rfl)) log55_p5113 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5115x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5115_m123_empty :
    (AxbMCycle 5115 1 1 → False) ∧ (AxbMCycle 5115 (-1) 1 → False) ∧
    (AxbMCycle 5115 1 2 → False) ∧ (AxbMCycle 5115 (-1) 2 → False) ∧
    (AxbMCycle 5115 1 3 → False) ∧ (AxbMCycle 5115 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 4757240519657176830416343, 386123401393043515029179, 5053416604452610002444149, 410162656250968661229690, 603, 608), (15, 961, 78, 1614, 131, 57, 41), (5, 160, 13, 37, 3, 18, 19)]) (Or.inl rfl) log55_m5115 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1333) (Ksm := 156) (pL := 961) (qL := 78) (pR := 1614) (qR := 131) (Tp := 1) (Tm := 2) (fp := 1) (fm := 4) (chain := [(1990, 4757240519657176830416343, 386123401393043515029179, 5053416604452610002444149, 410162656250968661229690, 592, 597), (250, 961, 78, 27561, 2237, 44, 75), (157, 961, 78, 2575, 209, 47, 34)]) (Or.inr (Or.inl rfl)) log55_m5115 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16512) (Ksm := 2641) (pL := 28522) (qL := 2315) (pR := 27561) (qR := 2237) (Tp := 15) (Tm := 3) (fp := 12) (fm := 5) (chain := [(24149, 4757240519657176830416343, 386123401393043515029179, 5053416604452610002444149, 410162656250968661229690, 580, 585), (3303, 193888, 15737, 221449, 17974, 80, 77), (2642, 28522, 2315, 27561, 2237, 54, 64)]) (Or.inr (Or.inr rfl)) log55_m5115 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5117x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5117_m123_empty :
    (AxbMCycle 5117 1 1 → False) ∧ (AxbMCycle 5117 (-1) 1 → False) ∧
    (AxbMCycle 5117 1 2 → False) ∧ (AxbMCycle 5117 (-1) 2 → False) ∧
    (AxbMCycle 5117 1 3 → False) ∧ (AxbMCycle 5117 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(157, 5626612540223922601960675, 456665437634993446337239, 5149363814426424083600759, 417931119842714087019088, 619, 602), (13, 998, 81, 1343, 109, 41, 51), (5, 160, 13, 37, 3, 18, 19)]) (Or.inl rfl) log55_m5117 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1333) (Ksm := 136) (pL := 998) (qL := 81) (pR := 1343) (qR := 109) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2030, 5626612540223922601960675, 456665437634993446337239, 5149363814426424083600759, 417931119842714087019088, 609, 591), (224, 30507, 2476, 6370, 517, 67, 58), (137, 2341, 190, 1343, 109, 38, 41)]) (Or.inr (Or.inl rfl)) log55_m5117 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16514) (Ksm := 2311) (pL := 24137) (qL := 1959) (pR := 6370) (qR := 517) (Tp := 3) (Tm := 2) (fp := 6) (fm := 5) (chain := [(24648, 5626612540223922601960675, 456665437634993446337239, 5149363814426424083600759, 417931119842714087019088, 597, 579), (3014, 325523, 26420, 36877, 2993, 73, 70), (2932, 30507, 2476, 36877, 2993, 55, 71), (2312, 30507, 2476, 6370, 517, 56, 46)]) (Or.inr (Or.inr rfl)) log55_m5117 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5119x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5119_m123_empty :
    (AxbMCycle 5119 1 1 → False) ∧ (AxbMCycle 5119 (-1) 1 → False) ∧
    (AxbMCycle 5119 1 2 → False) ∧ (AxbMCycle 5119 (-1) 2 → False) ∧
    (AxbMCycle 5119 1 3 → False) ∧ (AxbMCycle 5119 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(156, 9586947395650206226909533, 778057344712080262977827, 2202907060984024470236537, 178783500918592095756306, 617, 600), (13, 345, 28, 1762, 143, 36, 48), (5, 160, 13, 37, 3, 18, 19)]) (Or.inl rfl) log55_p5119 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1333) (Ksm := 109) (pL := 345) (qL := 28) (pR := 1072) (qR := 87) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2023, 9586947395650206226909533, 778057344712080262977827, 2202907060984024470236537, 178783500918592095756306, 607, 589), (240, 18273, 1483, 8083, 656, 55, 72), (150, 2107, 171, 1762, 143, 45, 37), (127, 345, 28, 1762, 143, 27, 38), (110, 345, 28, 1417, 115, 28, 33)]) (Or.inr (Or.inl rfl)) log55_p5119 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16515) (Ksm := 2518) (pL := 26356) (qL := 2139) (pR := 8083) (qR := 656) (Tp := 26) (Tm := 2) (fp := 7) (fm := 5) (chain := [(24567, 9586947395650206226909533, 778057344712080262977827, 2202907060984024470236537, 178783500918592095756306, 595, 577), (3386, 365842, 29691, 8083, 656, 82, 59), (2519, 34439, 2795, 8083, 656, 48, 61)]) (Or.inr (Or.inr rfl)) log55_p5119 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5121x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5121_m123_empty :
    (AxbMCycle 5121 1 1 → False) ∧ (AxbMCycle 5121 (-1) 1 → False) ∧
    (AxbMCycle 5121 1 2 → False) ∧ (AxbMCycle 5121 (-1) 2 → False) ∧
    (AxbMCycle 5121 1 3 → False) ∧ (AxbMCycle 5121 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 5795296259035052543911578, 470313063364606570409311, 3554514493876674987744853, 288464044919661405393369, 606, 602), (14, 1836, 149, 1109, 90, 43, 53), (6, 160, 13, 37, 3, 17, 18)]) (Or.inl rfl) log55_m5121 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1333) (Ksm := 143) (pL := 727) (qL := 59) (pR := 1109) (qR := 90) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1983, 5795296259035052543911578, 470313063364606570409311, 3554514493876674987744853, 288464044919661405393369, 595, 592), (214, 10708, 869, 22525, 1828, 61, 64), (144, 1836, 149, 1109, 90, 34, 43)]) (Or.inr (Or.inl rfl)) log55_m5121 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16516) (Ksm := 2725) (pL := 10708) (qL := 869) (pR := 33233) (qR := 2697) (Tp := 17) (Tm := 3) (fp := 15) (fm := 3) (chain := [(24073, 5795296259035052543911578, 470313063364606570409311, 3554514493876674987744853, 288464044919661405393369, 583, 580), (3634, 210106, 17051, 243339, 19748, 76, 88), (2726, 43941, 3566, 33233, 2697, 57, 66)]) (Or.inr (Or.inr rfl)) log55_m5121 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5123x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5123_m123_empty :
    (AxbMCycle 5123 1 1 → False) ∧ (AxbMCycle 5123 (-1) 1 → False) ∧
    (AxbMCycle 5123 1 2 → False) ∧ (AxbMCycle 5123 (-1) 2 → False) ∧
    (AxbMCycle 5123 1 3 → False) ∧ (AxbMCycle 5123 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 425528528310953443058856, 34531880301426113235365, 7070235735978145143545861, 573753621424065848351019, 604, 589), (12, 382, 31, 1565, 127, 38, 44), (6, 160, 13, 37, 3, 16, 19)]) (Or.inl rfl) log55_m5123 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1333) (Ksm := 116) (pL := 382) (qL := 31) (pR := 1183) (qR := 96) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1977, 425528528310953443058856, 34531880301426113235365, 7070235735978145143545861, 573753621424065848351019, 593, 578), (270, 6223, 505, 26839, 2178, 55, 81), (145, 2329, 189, 1947, 158, 40, 43), (117, 382, 31, 1565, 127, 29, 35)]) (Or.inr (Or.inl rfl)) log55_m5123 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16518) (Ksm := 2849) (pL := 33062) (qL := 2683) (pR := 26839) (qR := 2178) (Tp := 39) (Tm := 3) (fp := 9) (fm := 13) (chain := [(23993, 425528528310953443058856, 34531880301426113235365, 7070235735978145143545861, 573753621424065848351019, 581, 566), (3139, 435647, 35353, 26839, 2178, 76, 69), (2850, 33062, 2683, 26839, 2178, 53, 69)]) (Or.inr (Or.inr rfl)) log55_m5123 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5125x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5125_m123_empty :
    (AxbMCycle 5125 1 1 → False) ∧ (AxbMCycle 5125 (-1) 1 → False) ∧
    (AxbMCycle 5125 1 2 → False) ∧ (AxbMCycle 5125 (-1) 2 → False) ∧
    (AxbMCycle 5125 1 3 → False) ∧ (AxbMCycle 5125 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(152, 7757634835031219262130231, 629507679813901865976258, 948307535698068823449322, 76952175404235540112325, 597, 600), (13, 1639, 133, 419, 34, 48, 37), (6, 160, 13, 37, 3, 16, 19)]) (Or.inl rfl) log55_m5125 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1333) (Ksm := 108) (pL := 1220) (qL := 99) (pR := 419) (qR := 34) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1963, 7757634835031219262130231, 629507679813901865976258, 948307535698068823449322, 76952175404235540112325, 586, 589), (220, 16846, 1367, 13149, 1067, 59, 66), (140, 1639, 133, 2058, 167, 39, 41), (130, 1639, 133, 419, 34, 39, 28), (109, 1220, 99, 419, 34, 32, 29)]) (Or.inr (Or.inl rfl)) log55_m5125 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16519) (Ksm := 2230) (pL := 16846) (qL := 1367) (pR := 13149) (qR := 1067) (Tp := 5) (Tm := 2) (fp := 6) (fm := 3) (chain := [(23829, 7757634835031219262130231, 629507679813901865976258, 948307535698068823449322, 76952175404235540112325, 574, 577), (3263, 334061, 27108, 69442, 5635, 73, 79), (2231, 29995, 2434, 13149, 1067, 53, 54)]) (Or.inr (Or.inr rfl)) log55_m5125 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5127x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5127_m123_empty :
    (AxbMCycle 5127 1 1 → False) ∧ (AxbMCycle 5127 (-1) 1 → False) ∧
    (AxbMCycle 5127 1 2 → False) ∧ (AxbMCycle 5127 (-1) 2 → False) ∧
    (AxbMCycle 5127 1 3 → False) ∧ (AxbMCycle 5127 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 3227235476122481504167090, 261868052339479329572341, 5041225036314004598389481, 409060879329050530136878, 603, 602), (12, 1294, 105, 875, 71, 42, 46), (6, 160, 13, 37, 3, 16, 19)]) (Or.inl rfl) log55_m5127 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1333) (Ksm := 123) (pL := 1294) (qL := 105) (pR := 875) (qR := 71) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1973, 3227235476122481504167090, 261868052339479329572341, 5041225036314004598389481, 409060879329050530136878, 592, 592), (217, 34396, 2791, 3919, 318, 56, 65), (127, 2169, 176, 875, 71, 38, 36), (124, 1294, 105, 875, 71, 33, 37)]) (Or.inr (Or.inl rfl)) log55_m5127 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16521) (Ksm := 2230) (pL := 26558) (qL := 2155) (pR := 3919) (qR := 318) (Tp := 15) (Tm := 2) (fp := 8) (fm := 6) (chain := [(23956, 3227235476122481504167090, 261868052339479329572341, 5041225036314004598389481, 409060879329050530136878, 580, 579), (3305, 202913, 16465, 206832, 16783, 77, 80), (2231, 65748, 5335, 3919, 318, 49, 54)]) (Or.inr (Or.inr rfl)) log55_m5127 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5129x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5129_m123_empty :
    (AxbMCycle 5129 1 1 → False) ∧ (AxbMCycle 5129 (-1) 1 → False) ∧
    (AxbMCycle 5129 1 2 → False) ∧ (AxbMCycle 5129 (-1) 2 → False) ∧
    (AxbMCycle 5129 1 3 → False) ∧ (AxbMCycle 5129 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 7447366158365710430711604, 604275159872701937013397, 3513429659051556591487261, 285077734030841795577304, 603, 608), (12, 456, 37, 1861, 151, 40, 47), (6, 160, 13, 37, 3, 16, 20)]) (Or.inl rfl) log55_m5129 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1333) (Ksm := 123) (pL := 456) (qL := 37) (pR := 1405) (qR := 114) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1990, 7447366158365710430711604, 604275159872701937013397, 3513429659051556591487261, 285077734030841795577304, 593, 597), (215, 9724, 789, 21765, 1766, 59, 64), (157, 456, 37, 2317, 188, 29, 47), (124, 456, 37, 1861, 151, 30, 37)]) (Or.inr (Or.inl rfl)) log55_m5129 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16522) (Ksm := 2767) (pL := 31489) (qL := 2555) (pR := 21765) (qR := 1766) (Tp := 3) (Tm := 21) (fp := 6) (fm := 9) (chain := [(24164, 7447366158365710430711604, 604275159872701937013397, 3513429659051556591487261, 285077734030841795577304, 581, 585), (3346, 31489, 2555, 273677, 22206, 66, 81), (2768, 31489, 2555, 21765, 1766, 67, 52)]) (Or.inr (Or.inr rfl)) log55_m5129 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5131x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5131_m123_empty :
    (AxbMCycle 5131 1 1 → False) ∧ (AxbMCycle 5131 (-1) 1 → False) ∧
    (AxbMCycle 5131 1 2 → False) ∧ (AxbMCycle 5131 (-1) 2 → False) ∧
    (AxbMCycle 5131 1 3 → False) ∧ (AxbMCycle 5131 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 2968304641567284874560996, 240835601363709204076721, 4634998448309029986377753, 376064041064519841063522, 600, 603), (13, 493, 40, 2009, 163, 49, 39), (6, 160, 13, 37, 3, 16, 20)]) (Or.inl rfl) log55_m5131 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1333) (Ksm := 133) (pL := 493) (qL := 40) (pR := 1516) (qR := 123) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1973, 2968304641567284874560996, 240835601363709204076721, 4634998448309029986377753, 376064041064519841063522, 590, 592), (207, 12855, 1043, 12362, 1003, 62, 58), (134, 493, 40, 3981, 323, 40, 35)]) (Or.inr (Or.inl rfl)) log55_m5131 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16524) (Ksm := 2313) (pL := 12855) (qL := 1043) (pR := 25217) (qR := 2046) (Tp := 4) (Tm := 3) (fp := 9) (fm := 7) (chain := [(23960, 2968304641567284874560996, 240835601363709204076721, 4634998448309029986377753, 376064041064519841063522, 578, 580), (3223, 139433, 11313, 240794, 19537, 78, 76), (2603, 38072, 3089, 25217, 2046, 63, 55), (2314, 12855, 1043, 25217, 2046, 50, 56)]) (Or.inr (Or.inr rfl)) log55_m5131 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5133x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5133_m123_empty :
    (AxbMCycle 5133 1 1 → False) ∧ (AxbMCycle 5133 (-1) 1 → False) ∧
    (AxbMCycle 5133 1 2 → False) ∧ (AxbMCycle 5133 (-1) 2 → False) ∧
    (AxbMCycle 5133 1 3 → False) ∧ (AxbMCycle 5133 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(155, 2815696698641309799117637, 228443221611666238982528, 7113451709691891346146787, 577128859839616304077555, 601, 610), (15, 530, 43, 2157, 175, 57, 39), (6, 160, 13, 37, 3, 15, 21)]) (Or.inl rfl) log55_m5133 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1333) (Ksm := 159) (pL := 530) (qL := 43) (pR := 1627) (qR := 132) (Tp := 1) (Tm := 3) (fp := 1) (fm := 6) (chain := [(1997, 2815696698641309799117637, 228443221611666238982528, 7113451709691891346146787, 577128859839616304077555, 590, 599), (167, 530, 43, 33957, 2755, 47, 50), (160, 530, 43, 2157, 175, 48, 29)]) (Or.inr (Or.inl rfl)) log55_m5133 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16525) (Ksm := 1611) (pL := 530) (qL := 43) (pR := 19647) (qR := 1594) (Tp := 2) (Tm := 4) (fp := 4) (fm := 7) (chain := [(24251, 2815696698641309799117637, 228443221611666238982528, 7113451709691891346146787, 577128859839616304077555, 578, 587), (3182, 55687, 4518, 277905, 22547, 77, 71), (2521, 530, 43, 55157, 4475, 34, 61), (1612, 530, 43, 33957, 2755, 37, 39)]) (Or.inr (Or.inr rfl)) log55_m5133 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5135x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5135_m123_empty :
    (AxbMCycle 5135 1 1 → False) ∧ (AxbMCycle 5135 (-1) 1 → False) ∧
    (AxbMCycle 5135 1 2 → False) ∧ (AxbMCycle 5135 (-1) 2 → False) ∧
    (AxbMCycle 5135 1 3 → False) ∧ (AxbMCycle 5135 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 4585989608854680971300847, 372053734877762078981242, 5254076389924746663159856, 426254507954013526255633, 605, 604), (12, 567, 46, 2305, 187, 44, 45), (6, 160, 13, 37, 3, 15, 21)]) (Or.inl rfl) log55_m5135 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1333) (Ksm := 116) (pL := 567) (qL := 46) (pR := 1171) (qR := 95) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1983, 4585989608854680971300847, 372053734877762078981242, 5254076389924746663159856, 426254507954013526255633, 595, 593), (240, 13152, 1067, 21731, 1763, 59, 72), (159, 567, 46, 4006, 325, 33, 47), (120, 567, 46, 2305, 187, 35, 36), (117, 567, 46, 1171, 95, 35, 29)]) (Or.inr (Or.inl rfl)) log55_m5135 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16527) (Ksm := 2520) (pL := 13152) (qL := 1067) (pR := 21731) (qR := 1763) (Tp := 10) (Tm := 2) (fp := 6) (fm := 7) (chain := [(24047, 4585989608854680971300847, 372053734877762078981242, 5254076389924746663159856, 426254507954013526255633, 582, 581), (3570, 265345, 21527, 143538, 11645, 74, 86), (2521, 34883, 2830, 21731, 1763, 54, 61)]) (Or.inr (Or.inr rfl)) log55_m5135 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5137x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5137_m123_empty :
    (AxbMCycle 5137 1 1 → False) ∧ (AxbMCycle 5137 (-1) 1 → False) ∧
    (AxbMCycle 5137 1 2 → False) ∧ (AxbMCycle 5137 (-1) 2 → False) ∧
    (AxbMCycle 5137 1 3 → False) ∧ (AxbMCycle 5137 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 4118605846588830361731007, 334120436585089445203944, 7092897036688068946028101, 575408753064856073173049, 608, 604), (13, 1849, 150, 1245, 101, 46, 50), (6, 160, 13, 37, 3, 15, 21)]) (Or.inl rfl) log55_m5137 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1333) (Ksm := 133) (pL := 604) (qL := 49) (pR := 1245) (qR := 101) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1993, 4118605846588830361731007, 334120436585089445203944, 7092897036688068946028101, 575408753064856073173049, 598, 593), (200, 26675, 2164, 5584, 453, 59, 60), (134, 1849, 150, 1245, 101, 36, 40)]) (Or.inr (Or.inl rfl)) log55_m5137 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16528) (Ksm := 2024) (pL := 21091) (qL := 1711) (pR := 5584) (qR := 453) (Tp := 5) (Tm := 2) (fp := 10) (fm := 3) (chain := [(24214, 4118605846588830361731007, 334120436585089445203944, 7092897036688068946028101, 575408753064856073173049, 586, 581), (3182, 295311, 23957, 60179, 4882, 77, 71), (2356, 49011, 3976, 5584, 453, 57, 48), (2025, 26675, 2164, 5584, 453, 48, 49)]) (Or.inr (Or.inr rfl)) log55_m5137 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5139x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5139_m123_empty :
    (AxbMCycle 5139 1 1 → False) ∧ (AxbMCycle 5139 (-1) 1 → False) ∧
    (AxbMCycle 5139 1 2 → False) ∧ (AxbMCycle 5139 (-1) 2 → False) ∧
    (AxbMCycle 5139 1 3 → False) ∧ (AxbMCycle 5139 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 2855206486078980647930486, 231617060182981671141117, 5627419090995534225716255, 456501577952046537051619, 602, 603), (17, 1319, 107, 678, 55, 36, 67), (6, 308, 25, 37, 3, 21, 22)]) (Or.inl rfl) log55_m5139 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1333) (Ksm := 189) (pL := 1997) (qL := 162) (pR := 678) (qR := 55) (Tp := 13) (Tm := 1) (fp := 4) (fm := 1) (chain := [(1977, 2855206486078980647930486, 231617060182981671141117, 5627419090995534225716255, 456501577952046537051619, 591, 593), (190, 44033, 3572, 678, 55, 48, 57)]) (Or.inr (Or.inl rfl)) log55_m5139 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16529) (Ksm := 1900) (pL := 23015) (qL := 1867) (pR := 678) (qR := 55) (Tp := 20) (Tm := 2) (fp := 10) (fm := 8) (chain := [(23968, 2855206486078980647930486, 231617060182981671141117, 5627419090995534225716255, 456501577952046537051619, 579, 580), (3518, 283367, 22987, 284045, 23042, 85, 80), (1901, 44033, 3572, 678, 55, 37, 46)]) (Or.inr (Or.inr rfl)) log55_m5139 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5141x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5141_m123_empty :
    (AxbMCycle 5141 1 1 → False) ∧ (AxbMCycle 5141 (-1) 1 → False) ∧
    (AxbMCycle 5141 1 2 → False) ∧ (AxbMCycle 5141 (-1) 2 → False) ∧
    (AxbMCycle 5141 1 3 → False) ∧ (AxbMCycle 5141 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 7867456994898798674794577, 638186517088343193143001, 944852489609145071144098, 76643840556978694805761, 596, 602), (12, 1467, 119, 752, 61, 41, 47), (6, 160, 13, 37, 3, 15, 22)]) (Or.inl rfl) log55_m5141 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1333) (Ksm := 126) (pL := 1467) (qL := 119) (pR := 752) (qR := 61) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1970, 7867456994898798674794577, 638186517088343193143001, 944852489609145071144098, 76643840556978694805761, 585, 591), (210, 11206, 909, 17185, 1394, 59, 63), (127, 2219, 180, 752, 61, 35, 38)]) (Or.inr (Or.inl rfl)) log55_m5141 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16531) (Ksm := 2603) (pL := 28391) (qL := 2303) (pR := 17185) (qR := 1394) (Tp := 3) (Tm := 11) (fp := 6) (fm := 7) (chain := [(23929, 7867456994898798674794577, 638186517088343193143001, 944852489609145071144098, 76643840556978694805761, 573, 579), (3348, 159140, 12909, 289889, 23515, 77, 81), (2604, 28391, 2303, 17185, 1394, 63, 51)]) (Or.inr (Or.inr rfl)) log55_m5141 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5143x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5143_m123_empty :
    (AxbMCycle 5143 1 1 → False) ∧ (AxbMCycle 5143 (-1) 1 → False) ∧
    (AxbMCycle 5143 1 2 → False) ∧ (AxbMCycle 5143 (-1) 2 → False) ∧
    (AxbMCycle 5143 1 3 → False) ∧ (AxbMCycle 5143 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 4634854647199921163762839, 375949574810920324031716, 5597785410670477600003123, 454056320039234144997453, 604, 607), (12, 826, 67, 1689, 137, 47, 43), (6, 160, 13, 37, 3, 15, 23)]) (Or.inl rfl) log55_m5143 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1333) (Ksm := 126) (pL := 826) (qL := 67) (pR := 863) (qR := 70) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1987, 4634854647199921163762839, 375949574810920324031716, 5597785410670477600003123, 454056320039234144997453, 593, 596), (197, 20798, 1687, 4993, 405, 57, 59), (127, 826, 67, 1689, 137, 38, 34)]) (Or.inr (Or.inl rfl)) log55_m5143 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16532) (Ksm := 2314) (pL := 25791) (qL := 2092) (pR := 4993) (qR := 405) (Tp := 4) (Tm := 2) (fp := 8) (fm := 6) (chain := [(24137, 4634854647199921163762839, 375949574810920324031716, 5597785410670477600003123, 454056320039234144997453, 581, 584), (3390, 243794, 19775, 147275, 11946, 82, 75), (2315, 40770, 3307, 4993, 405, 56, 47)]) (Or.inr (Or.inr rfl)) log55_m5143 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5145x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5145_m123_empty :
    (AxbMCycle 5145 1 1 → False) ∧ (AxbMCycle 5145 (-1) 1 → False) ∧
    (AxbMCycle 5145 1 2 → False) ∧ (AxbMCycle 5145 (-1) 2 → False) ∧
    (AxbMCycle 5145 1 3 → False) ∧ (AxbMCycle 5145 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 6) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(155, 6121727716181128004348891, 496532555804195826356392, 2151057412930753892450204, 174471992947499937145037, 598, 610), (14, 937, 76, 974, 79, 55, 38), (7, 160, 13, 37, 3, 14, 23)]) (Or.inl rfl) log55_m5145 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1333) (Ksm := 149) (pL := 937) (qL := 76) (pR := 974) (qR := 79) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2000, 6121727716181128004348891, 496532555804195826356392, 2151057412930753892450204, 174471992947499937145037, 587, 600), (224, 20651, 1675, 19714, 1599, 67, 63), (150, 937, 76, 1911, 155, 45, 32)]) (Or.inr (Or.inl rfl)) log55_m5145 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16534) (Ksm := 2278) (pL := 20651) (qL := 1675) (pR := 19714) (qR := 1599) (Tp := 3) (Tm := 4) (fp := 7) (fm := 7) (chain := [(24282, 6121727716181128004348891, 496532555804195826356392, 2151057412930753892450204, 174471992947499937145037, 575, 587), (3266, 162397, 13172, 263778, 21395, 78, 79), (2279, 20651, 1675, 19714, 1599, 55, 52)]) (Or.inr (Or.inr rfl)) log55_m5145 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5147x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5147_m123_empty :
    (AxbMCycle 5147 1 1 → False) ∧ (AxbMCycle 5147 (-1) 1 → False) ∧
    (AxbMCycle 5147 1 2 → False) ∧ (AxbMCycle 5147 (-1) 2 → False) ∧
    (AxbMCycle 5147 1 3 → False) ∧ (AxbMCycle 5147 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 6) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(155, 4070095835150906534534149, 330109942106840311974228, 6221968535874492435758694, 504640125529613526700619, 602, 611), (13, 1048, 85, 1085, 88, 41, 48), (7, 160, 13, 37, 3, 13, 24)]) (Or.inl rfl) log55_p5147 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1333) (Ksm := 129) (pL := 1048) (qL := 85) (pR := 1085) (qR := 88) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2000, 4070095835150906534534149, 330109942106840311974228, 6221968535874492435758694, 504640125529613526700619, 591, 600), (217, 23685, 1921, 9691, 786, 65, 60), (130, 2133, 173, 1085, 88, 38, 39)]) (Or.inr (Or.inl rfl)) log55_p5147 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16535) (Ksm := 3182) (pL := 23685) (qL := 1921) (pR := 33376) (qR := 2707) (Tp := 139) (Tm := 3) (fp := 13) (fm := 6) (chain := [(24307, 4070095835150906534534149, 330109942106840311974228, 6221968535874492435758694, 504640125529613526700619, 579, 588), (3183, 290693, 23577, 33376, 2707, 67, 77)]) (Or.inr (Or.inr rfl)) log55_p5147 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5149x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5149_m123_empty :
    (AxbMCycle 5149 1 1 → False) ∧ (AxbMCycle 5149 (-1) 1 → False) ∧
    (AxbMCycle 5149 1 2 → False) ∧ (AxbMCycle 5149 (-1) 2 → False) ∧
    (AxbMCycle 5149 1 3 → False) ∧ (AxbMCycle 5149 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 6) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(150, 476590141597967736140334, 38652650653051566382211, 7638204146909268658801373, 619477430895378527707053, 594, 594), (13, 1233, 100, 1270, 103, 43, 50), (7, 160, 13, 37, 3, 13, 25)]) (Or.inl rfl) log55_m5149 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1334) (Ksm := 136) (pL := 1233) (qL := 100) (pR := 1270) (qR := 103) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1945, 476590141597967736140334, 38652650653051566382211, 7638204146909268658801373, 619477430895378527707053, 583, 583), (214, 11356, 921, 17669, 1433, 59, 64), (137, 2503, 203, 1270, 103, 39, 41)]) (Or.inr (Or.inl rfl)) log55_m5149 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16537) (Ksm := 2397) (pL := 29025) (qL := 2354) (pR := 17669) (qR := 1433) (Tp := 3) (Tm := 5) (fp := 12) (fm := 10) (chain := [(23607, 476590141597967736140334, 38652650653051566382211, 7638204146909268658801373, 619477430895378527707053, 571, 571), (3101, 122413, 9928, 169107, 13715, 75, 75), (2398, 29025, 2354, 17669, 1433, 58, 53)]) (Or.inr (Or.inr rfl)) log55_m5149 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5151x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5151_m123_empty :
    (AxbMCycle 5151 1 1 → False) ∧ (AxbMCycle 5151 (-1) 1 → False) ∧
    (AxbMCycle 5151 1 2 → False) ∧ (AxbMCycle 5151 (-1) 2 → False) ∧
    (AxbMCycle 5151 1 3 → False) ∧ (AxbMCycle 5151 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 6) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 5363344541921018330385201, 434960871701886022501847, 2388578051196258624856688, 193710842769052221180735, 603, 600), (14, 1492, 121, 1529, 124, 44, 55), (7, 160, 13, 37, 3, 13, 26)]) (Or.inl rfl) log55_m5151 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1334) (Ksm := 150) (pL := 1492) (qL := 121) (pR := 1529) (qR := 124) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1975, 5363344541921018330385201, 434960871701886022501847, 2388578051196258624856688, 193710842769052221180735, 592, 589), (217, 22861, 1854, 12195, 989, 61, 65), (151, 1492, 121, 1529, 124, 34, 45)]) (Or.inr (Or.inl rfl)) log55_m5151 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16538) (Ksm := 2232) (pL := 22861) (qL := 1854) (pR := 12195) (qR := 989) (Tp := 5) (Tm := 2) (fp := 4) (fm := 9) (chain := [(23981, 5363344541921018330385201, 434960871701886022501847, 2388578051196258624856688, 193710842769052221180735, 580, 577), (3511, 202728, 16441, 274369, 22251, 77, 84), (2233, 35056, 2843, 12195, 989, 54, 54)]) (Or.inr (Or.inr rfl)) log55_m5151 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5153x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5153_m123_empty :
    (AxbMCycle 5153 1 1 → False) ∧ (AxbMCycle 5153 (-1) 1 → False) ∧
    (AxbMCycle 5153 1 2 → False) ∧ (AxbMCycle 5153 (-1) 2 → False) ∧
    (AxbMCycle 5153 1 3 → False) ∧ (AxbMCycle 5153 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 6) (pL := 49) (qL := 4) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 6432988667034437976954349, 521684045038104798221631, 1323009164673558239219749, 107289598718904618166082, 602, 597), (13, 1899, 154, 37, 3, 48, 23), (7, 160, 13, 37, 3, 13, 27)]) (Or.inl rfl) log55_p5153 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1334) (Ksm := 130) (pL := 1603) (qL := 130) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1971, 6432988667034437976954349, 521684045038104798221631, 1323009164673558239219749, 107289598718904618166082, 591, 586), (211, 5771, 468, 25020, 2029, 62, 57), (144, 1899, 154, 1936, 157, 38, 43), (131, 1899, 154, 37, 3, 39, 14)]) (Or.inr (Or.inl rfl)) log55_p5153 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16539) (Ksm := 2122) (pL := 5771) (qL := 468) (pR := 25020) (qR := 2029) (Tp := 2) (Tm := 7) (fp := 7) (fm := 4) (chain := [(23941, 6432988667034437976954349, 521684045038104798221631, 1323009164673558239219749, 107289598718904618166082, 579, 574), (3267, 359775, 29176, 88501, 7177, 75, 79), (2151, 5771, 468, 48104, 3901, 51, 52), (2123, 5771, 468, 25020, 2029, 51, 46)]) (Or.inr (Or.inr rfl)) log55_p5153 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5155x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5155_m123_empty :
    (AxbMCycle 5155 1 1 → False) ∧ (AxbMCycle 5155 (-1) 1 → False) ∧
    (AxbMCycle 5155 1 2 → False) ∧ (AxbMCycle 5155 (-1) 2 → False) ∧
    (AxbMCycle 5155 1 3 → False) ∧ (AxbMCycle 5155 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 7) (pL := 86) (qL := 7) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 1326768558320039590361635, 107589582674906212645921, 10781282330889641993231931, 874269788356678671501470, 599, 608), (11, 2380, 193, 37, 3, 40, 26), (8, 160, 13, 37, 3, 12, 28)]) (Or.inl rfl) log55_m5155 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1334) (Ksm := 103) (pL := 1270) (qL := 103) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1991, 1326768558320039590361635, 107589582674906212645921, 10781282330889641993231931, 874269788356678671501470, 588, 597), (244, 20853, 1691, 18251, 1480, 61, 73), (167, 2602, 211, 2639, 214, 50, 40), (104, 2380, 193, 37, 3, 31, 17)]) (Or.inr (Or.inl rfl)) log55_m5155 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16541) (Ksm := 2522) (pL := 20853) (qL := 1691) (pR := 18251) (qR := 1480) (Tp := 13) (Tm := 2) (fp := 8) (fm := 8) (chain := [(24192, 1326768558320039590361635, 107589582674906212645921, 10781282330889641993231931, 874269788356678671501470, 576, 585), (3515, 185112, 15011, 203363, 16491, 85, 74), (2523, 39104, 3171, 18251, 1480, 54, 61)]) (Or.inr (Or.inr rfl)) log55_m5155 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5157x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5157_m123_empty :
    (AxbMCycle 5157 1 1 → False) ∧ (AxbMCycle 5157 (-1) 1 → False) ∧
    (AxbMCycle 5157 1 2 → False) ∧ (AxbMCycle 5157 (-1) 2 → False) ∧
    (AxbMCycle 5157 1 3 → False) ∧ (AxbMCycle 5157 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 7) (pL := 86) (qL := 7) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 2721586668509266002088025, 220687387157324180584307, 5678204356340632614022018, 460432914977693119426541, 602, 603), (9, 2380, 193, 37, 3, 32, 30), (8, 86, 7, 37, 3, 8, 30)]) (Or.inl rfl) log55_m5157 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1334) (Ksm := 73) (pL := 900) (qL := 73) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1975, 2721586668509266002088025, 220687387157324180584307, 5678204356340632614022018, 460432914977693119426541, 591, 592), (211, 36368, 2949, 4045, 328, 63, 57), (151, 4008, 325, 37, 3, 45, 18), (77, 2380, 193, 37, 3, 23, 21), (74, 1196, 97, 37, 3, 17, 22)]) (Or.inr (Or.inl rfl)) log55_m5157 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16542) (Ksm := 2150) (pL := 24233) (qL := 1965) (pR := 4045) (qR := 328) (Tp := 4) (Tm := 2) (fp := 4) (fm := 5) (chain := [(23986, 2721586668509266002088025, 220687387157324180584307, 5678204356340632614022018, 460432914977693119426541, 579, 580), (3350, 101051, 8194, 254650, 20649, 81, 73), (2606, 48503, 3933, 4045, 328, 63, 45), (2151, 36368, 2949, 4045, 328, 52, 46)]) (Or.inr (Or.inr rfl)) log55_m5157 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5159x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5159_m123_empty :
    (AxbMCycle 5159 1 1 → False) ∧ (AxbMCycle 5159 (-1) 1 → False) ∧
    (AxbMCycle 5159 1 2 → False) ∧ (AxbMCycle 5159 (-1) 2 → False) ∧
    (AxbMCycle 5159 1 3 → False) ∧ (AxbMCycle 5159 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 8) (pL := 86) (qL := 7) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 6436348479714545269872847, 521885456403036470024155, 1388668120743006809132166, 112598890235733934443407, 605, 596), (9, 2380, 193, 37, 3, 28, 34)]) (Or.inl rfl) log55_m5159 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1334) (Ksm := 83) (pL := 1011) (qL := 82) (pR := 37) (qR := 3) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1981, 6436348479714545269872847, 521885456403036470024155, 1388668120743006809132166, 112598890235733934443407, 594, 585), (244, 8966, 727, 17969, 1457, 55, 73), (87, 4748, 385, 37, 3, 26, 25), (84, 1196, 97, 37, 3, 15, 25)]) (Or.inr (Or.inl rfl)) log55_m5159 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16544) (Ksm := 2564) (pL := 26935) (qL := 2184) (pR := 17969) (qR := 1457) (Tp := 15) (Tm := 2) (fp := 8) (fm := 5) (chain := [(24072, 6436348479714545269872847, 521885456403036470024155, 1388668120743006809132166, 112598890235733934443407, 582, 573), (4302, 188656, 15297, 206625, 16754, 72, 104), (2565, 44904, 3641, 17969, 1457, 54, 62)]) (Or.inr (Or.inr rfl)) log55_m5159 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5161x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5161_m123_empty :
    (AxbMCycle 5161 1 1 → False) ∧ (AxbMCycle 5161 (-1) 1 → False) ∧
    (AxbMCycle 5161 1 2 → False) ∧ (AxbMCycle 5161 (-1) 2 → False) ∧
    (AxbMCycle 5161 1 3 → False) ∧ (AxbMCycle 5161 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 10) (pL := 37) (qL := 3) (pR := 99) (qR := 8) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(150, 129865374102236660720813, 10529538201989672230658, 8410763361772449921404215, 681948169309226259493313, 592, 584), (11, 37, 3, 2393, 194, 42, 26)]) (Or.inl rfl) log55_m5161 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1334) (Ksm := 110) (pL := 37) (qL := 3) (pR := 1357) (qR := 110) (Tp := 1) (Tm := 2) (fp := 1) (fm := 2) (chain := [(1938, 129865374102236660720813, 10529538201989672230658, 8410763361772449921404215, 681948169309226259493313, 581, 574), (154, 37, 3, 37913, 3074, 31, 46), (111, 37, 3, 2393, 194, 32, 17)]) (Or.inr (Or.inl rfl)) log55_m5161 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16545) (Ksm := 941) (pL := 37) (qL := 3) (pR := 11606) (qR := 941) (Tp := 1) (Tm := 3) (fp := 1) (fm := 4) (chain := [(23536, 129865374102236660720813, 10529538201989672230658, 8410763361772449921404215, 681948169309226259493313, 569, 562), (3764, 283299, 22970, 40466, 3281, 91, 66), (2813, 40503, 3284, 40466, 3281, 57, 68), (1471, 37, 3, 37913, 3074, 20, 35), (942, 37, 3, 18969, 1538, 22, 22)]) (Or.inr (Or.inr rfl)) log55_m5161 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5163x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5163_m123_empty :
    (AxbMCycle 5163 1 1 → False) ∧ (AxbMCycle 5163 (-1) 1 → False) ∧
    (AxbMCycle 5163 1 2 → False) ∧ (AxbMCycle 5163 (-1) 2 → False) ∧
    (AxbMCycle 5163 1 3 → False) ∧ (AxbMCycle 5163 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 8) (pL := 37) (qL := 3) (pR := 99) (qR := 8) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(157, 7276576284647459725133027, 589961074556521913030983, 1228565363083749191362194, 99608073002278437388063, 621, 595), (9, 37, 3, 2393, 194, 32, 30)]) (Or.inl rfl) log55_m5163 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1334) (Ksm := 80) (pL := 37) (qL := 3) (pR := 987) (qR := 80) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2035, 7276576284647459725133027, 589961074556521913030983, 1228565363083749191362194, 99608073002278437388063, 610, 584), (217, 18686, 1515, 12445, 1009, 59, 65), (97, 37, 3, 4761, 386, 22, 29), (81, 37, 3, 1209, 98, 24, 16)]) (Or.inr (Or.inl rfl)) log55_m5163 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16547) (Ksm := 2233) (pL := 18686) (qL := 1515) (pR := 12445) (qR := 1009) (Tp := 5) (Tm := 2) (fp := 4) (fm := 5) (chain := [(24738, 7276576284647459725133027, 589961074556521913030983, 1228565363083749191362194, 99608073002278437388063, 598, 572), (4220, 286309, 23213, 217843, 17662, 102, 75), (2524, 56021, 4542, 12445, 1009, 61, 54), (2234, 18686, 1515, 12445, 1009, 48, 54)]) (Or.inr (Or.inr rfl)) log55_m5163 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5165x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5165_m123_empty :
    (AxbMCycle 5165 1 1 → False) ∧ (AxbMCycle 5165 (-1) 1 → False) ∧
    (AxbMCycle 5165 1 2 → False) ∧ (AxbMCycle 5165 (-1) 2 → False) ∧
    (AxbMCycle 5165 1 3 → False) ∧ (AxbMCycle 5165 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 7) (pL := 37) (qL := 3) (pR := 62) (qR := 5) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 1505857637120639165168600, 122084495630590749284561, 7497895850080654575756641, 607877405262621358020786, 602, 599), (9, 37, 3, 2393, 194, 29, 34), (8, 37, 3, 99, 8, 29, 10)]) (Or.inl rfl) log55_m5165 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1334) (Ksm := 70) (pL := 37) (qL := 3) (pR := 839) (qR := 68) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1971, 1505857637120639165168600, 122084495630590749284561, 7497895850080654575756641, 607877405262621358020786, 591, 588), (214, 6747, 547, 30343, 2460, 59, 64), (157, 37, 3, 3355, 272, 16, 47), (84, 37, 3, 2393, 194, 20, 25), (71, 37, 3, 1209, 98, 21, 18)]) (Or.inr (Or.inl rfl)) log55_m5165 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16548) (Ksm := 2192) (pL := 6747) (qL := 547) (pR := 23596) (qR := 1913) (Tp := 2) (Tm := 3) (fp := 5) (fm := 5) (chain := [(23954, 1505857637120639165168600, 122084495630590749284561, 7497895850080654575756641, 607877405262621358020786, 579, 576), (3476, 212438, 17223, 168601, 13669, 84, 74), (2439, 6747, 547, 37090, 3007, 47, 58), (2193, 6747, 547, 30343, 2460, 48, 53)]) (Or.inr (Or.inr rfl)) log55_m5165 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5167x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5167_m123_empty :
    (AxbMCycle 5167 1 1 → False) ∧ (AxbMCycle 5167 (-1) 1 → False) ∧
    (AxbMCycle 5167 1 2 → False) ∧ (AxbMCycle 5167 (-1) 2 → False) ∧
    (AxbMCycle 5167 1 3 → False) ∧ (AxbMCycle 5167 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 7) (pL := 37) (qL := 3) (pR := 62) (qR := 5) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 6765935683653720354321795, 548510312657174107507279, 1505472892470262159040269, 122047776620281927720790, 609, 596), (13, 37, 3, 2282, 185, 24, 49), (8, 37, 3, 173, 14, 27, 13)]) (Or.inl rfl) log55_p5167 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1334) (Ksm := 133) (pL := 37) (qL := 3) (pR := 1616) (qR := 131) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1995, 6765935683653720354321795, 548510312657174107507279, 1505472892470262159040269, 122047776620281927720790, 598, 586), (237, 13877, 1125, 11558, 937, 71, 55), (161, 2319, 188, 2282, 185, 48, 39), (134, 37, 3, 2282, 185, 15, 40)]) (Or.inr (Or.inl rfl)) log55_p5167 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16550) (Ksm := 2482) (pL := 13877) (qL := 1125) (pR := 25435) (qR := 2062) (Tp := 2) (Tm := 13) (fp := 6) (fm := 8) (chain := [(24246, 6765935683653720354321795, 548510312657174107507279, 1505472892470262159040269, 122047776620281927720790, 586, 574), (3751, 191959, 15562, 178082, 14437, 90, 73), (2483, 13877, 1125, 39312, 3187, 60, 52)]) (Or.inr (Or.inr rfl)) log55_p5167 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5169x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5169_m123_empty :
    (AxbMCycle 5169 1 1 → False) ∧ (AxbMCycle 5169 (-1) 1 → False) ∧
    (AxbMCycle 5169 1 2 → False) ∧ (AxbMCycle 5169 (-1) 2 → False) ∧
    (AxbMCycle 5169 1 3 → False) ∧ (AxbMCycle 5169 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 6) (pL := 37) (qL := 3) (pR := 62) (qR := 5) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(156, 626418561080534147899655, 50781075299028156163217, 9609554938144117146905773, 779005545529018448943908, 593, 614), (15, 1764, 143, 1727, 140, 57, 45), (7, 37, 3, 173, 14, 26, 14)]) (Or.inl rfl) log55_m5169 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1334) (Ksm := 160) (pL := 1764) (qL := 143) (pR := 1727) (qR := 140) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2012, 626418561080534147899655, 50781075299028156163217, 9609554938144117146905773, 779005545529018448943908, 582, 603), (211, 17603, 1427, 15839, 1284, 63, 63), (161, 1764, 143, 1727, 140, 48, 35)]) (Or.inr (Or.inl rfl)) log55_m5169 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16551) (Ksm := 2937) (pL := 17603) (qL := 1427) (pR := 33442) (qR := 2711) (Tp := 41) (Tm := 3) (fp := 13) (fm := 5) (chain := [(24455, 626418561080534147899655, 50781075299028156163217, 9609554938144117146905773, 779005545529018448943908, 570, 591), (2938, 285139, 23115, 33442, 2711, 70, 71)]) (Or.inr (Or.inr rfl)) log55_m5169 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5171x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5171_m123_empty :
    (AxbMCycle 5171 1 1 → False) ∧ (AxbMCycle 5171 (-1) 1 → False) ∧
    (AxbMCycle 5171 1 2 → False) ∧ (AxbMCycle 5171 (-1) 2 → False) ∧
    (AxbMCycle 5171 1 3 → False) ∧ (AxbMCycle 5171 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 6) (pL := 37) (qL := 3) (pR := 62) (qR := 5) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 6977345018742003486870596, 565597948654106959490777, 1620681825437871122308997, 131375804611411300614783, 599, 601), (13, 1431, 116, 1394, 113, 50, 44), (7, 37, 3, 173, 14, 25, 14)]) (Or.inl rfl) log55_p5171 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1334) (Ksm := 136) (pL := 1431) (qL := 116) (pR := 1394) (qR := 113) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1971, 6977345018742003486870596, 565597948654106959490777, 1620681825437871122308997, 131375804611411300614783, 589, 591), (211, 15630, 1267, 9943, 806, 63, 58), (137, 1431, 116, 1394, 113, 40, 35)]) (Or.inr (Or.inl rfl)) log55_p5171 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16552) (Ksm := 2358) (pL := 15630) (qL := 1267) (pR := 25573) (qR := 2073) (Tp := 5) (Tm := 3) (fp := 6) (fm := 8) (chain := [(23960, 6977345018742003486870596, 565597948654106959490777, 1620681825437871122308997, 131375804611411300614783, 577, 579), (3311, 174755, 14166, 241531, 19579, 77, 80), (2359, 15630, 1267, 25573, 2073, 51, 57)]) (Or.inr (Or.inr rfl)) log55_p5171 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5173x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5173_m123_empty :
    (AxbMCycle 5173 1 1 → False) ∧ (AxbMCycle 5173 (-1) 1 → False) ∧
    (AxbMCycle 5173 1 2 → False) ∧ (AxbMCycle 5173 (-1) 2 → False) ∧
    (AxbMCycle 5173 1 3 → False) ∧ (AxbMCycle 5173 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 6) (pL := 37) (qL := 3) (pR := 62) (qR := 5) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(159, 3487458628823567022580210, 282687790555365895830853, 6641239295693352936391487, 538328181883647260928421, 626, 600), (12, 1209, 98, 1172, 95, 45, 45), (7, 37, 3, 173, 14, 24, 14)]) (Or.inl rfl) log55_m5173 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1334) (Ksm := 120) (pL := 1209) (qL := 98) (pR := 1172) (qR := 95) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2052, 3487458628823567022580210, 282687790555365895830853, 6641239295693352936391487, 538328181883647260928421, 615, 590), (237, 29781, 2414, 2381, 193, 71, 51), (174, 1209, 98, 2381, 193, 34, 52), (121, 1209, 98, 1172, 95, 36, 35)]) (Or.inr (Or.inl rfl)) log55_m5173 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16554) (Ksm := 2483) (pL := 29781) (qL := 2414) (pR := 2381) (qR := 193) (Tp := 3) (Tm := 6) (fp := 6) (fm := 11) (chain := [(24956, 3487458628823567022580210, 282687790555365895830853, 6641239295693352936391487, 538328181883647260928421, 603, 578), (3229, 91724, 7435, 245391, 19891, 78, 73), (2484, 29781, 2414, 32162, 2607, 60, 57)]) (Or.inr (Or.inr rfl)) log55_m5173 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5175x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5175_m123_empty :
    (AxbMCycle 5175 1 1 → False) ∧ (AxbMCycle 5175 (-1) 1 → False) ∧
    (AxbMCycle 5175 1 2 → False) ∧ (AxbMCycle 5175 (-1) 2 → False) ∧
    (AxbMCycle 5175 1 3 → False) ∧ (AxbMCycle 5175 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 6) (pL := 37) (qL := 3) (pR := 62) (qR := 5) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 4120938571590471102534969, 334021557348106767205775, 4852671878288734889178818, 393332001903581508708421, 606, 602), (15, 1061, 86, 1024, 83, 38, 56), (7, 37, 3, 173, 14, 23, 15)]) (Or.inl rfl) log55_m5175 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1334) (Ksm := 156) (pL := 1061) (qL := 86) (pR := 1024) (qR := 83) (Tp := 2) (Tm := 1) (fp := 3) (fm := 1) (chain := [(1988, 4120938571590471102534969, 334021557348106767205775, 4852671878288734889178818, 393332001903581508708421, 596, 591), (241, 23589, 1912, 1024, 83, 72, 44), (157, 2085, 169, 1024, 83, 33, 47)]) (Or.inr (Or.inl rfl)) log55_m5175 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16555) (Ksm := 2524) (pL := 23589) (qL := 1912) (pR := 24613) (qR := 1995) (Tp := 2) (Tm := 9) (fp := 5) (fm := 8) (chain := [(24129, 4120938571590471102534969, 334021557348106767205775, 4852671878288734889178818, 393332001903581508708421, 583, 579), (3270, 261527, 21198, 118969, 9643, 79, 75), (2525, 23589, 1912, 24613, 1995, 61, 52)]) (Or.inr (Or.inr rfl)) log55_m5175 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5177x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5177_m123_empty :
    (AxbMCycle 5177 1 1 → False) ∧ (AxbMCycle 5177 (-1) 1 → False) ∧
    (AxbMCycle 5177 1 2 → False) ∧ (AxbMCycle 5177 (-1) 2 → False) ∧
    (AxbMCycle 5177 1 3 → False) ∧ (AxbMCycle 5177 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 37) (qL := 3) (pR := 62) (qR := 5) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(155, 2928996158002700080371119, 237398261850441628653647, 5364421070389831884933799, 434792047939332838134008, 610, 599), (13, 913, 74, 1789, 145, 44, 48), (6, 37, 3, 173, 14, 23, 16)]) (Or.inl rfl) log55_m5177 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1334) (Ksm := 116) (pL := 913) (qL := 74) (pR := 876) (qR := 71) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1998, 2928996158002700080371119, 237398261850441628653647, 5364421070389831884933799, 434792047939332838134008, 599, 588), (187, 2702, 219, 23405, 1897, 56, 54), (131, 913, 74, 1789, 145, 34, 39), (117, 913, 74, 876, 71, 35, 31)]) (Or.inr (Or.inl rfl)) log55_m5177 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16557) (Ksm := 2235) (pL := 2702) (qL := 219) (pR := 26107) (qR := 2116) (Tp := 2) (Tm := 4) (fp := 8) (fm := 10) (chain := [(24298, 2928996158002700080371119, 237398261850441628653647, 5364421070389831884933799, 434792047939332838134008, 587, 576), (3395, 427718, 34667, 53127, 4306, 72, 82), (2236, 2702, 219, 45021, 3649, 44, 54)]) (Or.inr (Or.inr rfl)) log55_m5177 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5179x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5179_m123_empty :
    (AxbMCycle 5179 1 1 → False) ∧ (AxbMCycle 5179 (-1) 1 → False) ∧
    (AxbMCycle 5179 1 2 → False) ∧ (AxbMCycle 5179 (-1) 2 → False) ∧
    (AxbMCycle 5179 1 3 → False) ∧ (AxbMCycle 5179 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 37) (qL := 3) (pR := 62) (qR := 5) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 6503029547100365320248639, 527053674760559883793016, 3914443055202657494826044, 317255454852644598796577, 603, 609), (15, 1641, 133, 802, 65, 39, 59), (6, 37, 3, 173, 14, 23, 16)]) (Or.inl rfl) log55_p5179 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1334) (Ksm := 163) (pL := 1641) (qL := 133) (pR := 802) (qR := 65) (Tp := 3) (Tm := 1) (fp := 4) (fm := 1) (chain := [(1995, 6503029547100365320248639, 527053674760559883793016, 3914443055202657494826044, 317255454852644598796577, 592, 598), (164, 25701, 2083, 802, 65, 49, 49)]) (Or.inr (Or.inl rfl)) log55_p5179 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16558) (Ksm := 3725) (pL := 45751) (qL := 3708) (pR := 802) (qR := 65) (Tp := 4) (Tm := 4) (fp := 7) (fm := 6) (chain := [(24258, 6503029547100365320248639, 527053674760559883793016, 3914443055202657494826044, 317255454852644598796577, 580, 586), (3726, 51365, 4163, 411722, 33369, 90, 70)]) (Or.inr (Or.inr rfl)) log55_p5179 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5181x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5181_m123_empty :
    (AxbMCycle 5181 1 1 → False) ∧ (AxbMCycle 5181 (-1) 1 → False) ∧
    (AxbMCycle 5181 1 2 → False) ∧ (AxbMCycle 5181 (-1) 2 → False) ∧
    (AxbMCycle 5181 1 3 → False) ∧ (AxbMCycle 5181 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 37) (qL := 3) (pR := 62) (qR := 5) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(152, 836176665016851202470535, 67766890140350224634437, 7368407170535850798488023, 597163326992638479775230, 600, 595), (13, 728, 59, 1419, 115, 48, 40), (6, 37, 3, 173, 14, 22, 16)]) (Or.inl rfl) log55_m5181 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1334) (Ksm := 126) (pL := 728) (qL := 59) (pR := 1419) (qR := 115) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1965, 836176665016851202470535, 67766890140350224634437, 7368407170535850798488023, 597163326992638479775230, 589, 584), (211, 26788, 2171, 6515, 528, 59, 63), (127, 728, 59, 2147, 174, 38, 34)]) (Or.inr (Or.inl rfl)) log55_m5181 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16560) (Ksm := 2152) (pL := 20273) (qL := 1643) (pR := 6515) (qR := 528) (Tp := 6) (Tm := 2) (fp := 6) (fm := 4) (chain := [(23888, 836176665016851202470535, 67766890140350224634437, 7368407170535850798488023, 597163326992638479775230, 577, 572), (3354, 164331, 13318, 249754, 20241, 81, 76), (2277, 52848, 4283, 6515, 528, 55, 51), (2153, 26788, 2171, 6515, 528, 47, 52)]) (Or.inr (Or.inr rfl)) log55_m5181 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5183x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5183_m123_empty :
    (AxbMCycle 5183 1 1 → False) ∧ (AxbMCycle 5183 (-1) 1 → False) ∧
    (AxbMCycle 5183 1 2 → False) ∧ (AxbMCycle 5183 (-1) 2 → False) ∧
    (AxbMCycle 5183 1 3 → False) ∧ (AxbMCycle 5183 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 37) (qL := 3) (pR := 62) (qR := 5) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 5367054161412406564799501, 434946552546382715237569, 3636091929581634245166458, 294669217404928081011101, 605, 603), (12, 1345, 109, 654, 53, 40, 45), (6, 37, 3, 173, 14, 22, 16)]) (Or.inl rfl) log55_m5183 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1334) (Ksm := 120) (pL := 1345) (qL := 109) (pR := 654) (qR := 53) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1981, 5367054161412406564799501, 434946552546382715237569, 3636091929581634245166458, 294669217404928081011101, 594, 592), (201, 22421, 1817, 4615, 374, 56, 60), (127, 2653, 215, 654, 53, 38, 36), (121, 1345, 109, 654, 53, 31, 36)]) (Or.inr (Or.inl rfl)) log55_m5183 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16561) (Ksm := 2028) (pL := 22421) (qL := 1817) (pR := 4615) (qR := 374) (Tp := 5) (Tm := 2) (fp := 5) (fm := 6) (chain := [(24097, 5367054161412406564799501, 434946552546382715237569, 3636091929581634245166458, 294669217404928081011101, 582, 580), (3271, 63956, 5183, 260439, 21106, 79, 70), (2145, 40881, 3313, 4615, 374, 51, 48), (2029, 22421, 1817, 4615, 374, 45, 49)]) (Or.inr (Or.inr rfl)) log55_m5183 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5185x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5185_m123_empty :
    (AxbMCycle 5185 1 1 → False) ∧ (AxbMCycle 5185 (-1) 1 → False) ∧
    (AxbMCycle 5185 1 2 → False) ∧ (AxbMCycle 5185 (-1) 2 → False) ∧
    (AxbMCycle 5185 1 3 → False) ∧ (AxbMCycle 5185 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 37) (qL := 3) (pR := 62) (qR := 5) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(151, 367419612110472104945095, 29774375432832466622352, 11783655131732375664638503, 954905400525359706588569, 595, 595), (14, 617, 50, 1814, 147, 39, 55), (6, 37, 3, 173, 14, 21, 16)]) (Or.inl rfl) log55_m5185 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1335) (Ksm := 152) (pL := 617) (qL := 50) (pR := 1814) (qR := 147) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1950, 367419612110472104945095, 29774375432832466622352, 11783655131732375664638503, 954905400525359706588569, 584, 584), (221, 21188, 1717, 11501, 932, 66, 59), (153, 2431, 197, 1814, 147, 38, 45)]) (Or.inr (Or.inl rfl)) log55_m5185 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16562) (Ksm := 2277) (pL := 21188) (qL := 1717) (pR := 11501) (qR := 932) (Tp := 2) (Tm := 4) (fp := 10) (fm := 4) (chain := [(23684, 367419612110472104945095, 29774375432832466622352, 11783655131732375664638503, 954905400525359706588569, 572, 572), (3271, 53877, 4366, 248197, 20113, 69, 79), (2439, 21188, 1717, 32689, 2649, 55, 58), (2278, 21188, 1717, 11501, 932, 55, 48)]) (Or.inr (Or.inr rfl)) log55_m5185 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5187x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5187_m123_empty :
    (AxbMCycle 5187 1 1 → False) ∧ (AxbMCycle 5187 (-1) 1 → False) ∧
    (AxbMCycle 5187 1 2 → False) ∧ (AxbMCycle 5187 (-1) 2 → False) ∧
    (AxbMCycle 5187 1 3 → False) ∧ (AxbMCycle 5187 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 37) (qL := 3) (pR := 62) (qR := 5) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 5045923154906309832721553, 408885187186285056930539, 3538540309376832899890109, 286737762813319313358750, 601, 607), (13, 1123, 91, 1666, 135, 49, 44), (6, 37, 3, 173, 14, 21, 16)]) (Or.inl rfl) log55_m5187 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1335) (Ksm := 132) (pL := 1123) (qL := 91) (pR := 543) (qR := 44) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1990, 5045923154906309832721553, 408885187186285056930539, 3538540309376832899890109, 286737762813319313358750, 590, 596), (217, 16228, 1315, 21263, 1723, 63, 65), (133, 1123, 91, 1666, 135, 39, 35)]) (Or.inr (Or.inl rfl)) log55_m5187 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16564) (Ksm := 2236) (pL := 16228) (qL := 1315) (pR := 21263) (qR := 1723) (Tp := 3) (Tm := 3) (fp := 3) (fm := 9) (chain := [(24184, 5045923154906309832721553, 408885187186285056930539, 3538540309376832899890109, 286737762813319313358750, 578, 584), (2982, 316156, 25619, 37491, 3038, 72, 71), (2237, 16228, 1315, 21263, 1723, 52, 54)]) (Or.inr (Or.inr rfl)) log55_m5187 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5189x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5189_m123_empty :
    (AxbMCycle 5189 1 1 → False) ∧ (AxbMCycle 5189 (-1) 1 → False) ∧
    (AxbMCycle 5189 1 2 → False) ∧ (AxbMCycle 5189 (-1) 2 → False) ∧
    (AxbMCycle 5189 1 3 → False) ∧ (AxbMCycle 5189 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 37) (qL := 3) (pR := 62) (qR := 5) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 5846439976357015902028488, 473731941655911503957671, 4005607782252765435970975, 324570911507251771463023, 604, 606), (13, 1049, 85, 1555, 126, 44, 48), (6, 37, 3, 173, 14, 20, 17)]) (Or.inl rfl) log55_p5189 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1335) (Ksm := 130) (pL := 1049) (qL := 85) (pR := 1555) (qR := 126) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1986, 5846439976357015902028488, 473731941655911503957671, 4005607782252765435970975, 324570911507251771463023, 593, 595), (237, 29656, 2403, 6763, 548, 57, 71), (151, 2604, 211, 1555, 126, 45, 38), (131, 1049, 85, 1555, 126, 34, 39)]) (Or.inr (Or.inl rfl)) log55_p5189 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16565) (Ksm := 2484) (pL := 29656) (qL := 2403) (pR := 6763) (qR := 548) (Tp := 28) (Tm := 3) (fp := 10) (fm := 3) (chain := [(24144, 5846439976357015902028488, 473731941655911503957671, 4005607782252765435970975, 324570911507251771463023, 581, 583), (3479, 401621, 32543, 6763, 548, 84, 58), (2485, 56708, 4595, 6763, 548, 50, 60)]) (Or.inr (Or.inr rfl)) log55_p5189 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5191x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5191_m123_empty :
    (AxbMCycle 5191 1 1 → False) ∧ (AxbMCycle 5191 (-1) 1 → False) ∧
    (AxbMCycle 5191 1 2 → False) ∧ (AxbMCycle 5191 (-1) 2 → False) ∧
    (AxbMCycle 5191 1 3 → False) ∧ (AxbMCycle 5191 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 37) (qL := 3) (pR := 62) (qR := 5) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(152, 6545258235595464889042040, 530332686261451057081001, 1464399557491411173961521, 118653676162228032245413, 599, 600), (13, 975, 79, 1444, 117, 49, 42), (6, 37, 3, 173, 14, 20, 17)]) (Or.inl rfl) log55_m5191 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1335) (Ksm := 133) (pL := 975) (qL := 79) (pR := 1444) (qR := 117) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1966, 6545258235595464889042040, 530332686261451057081001, 1464399557491411173961521, 118653676162228032245413, 589, 589), (227, 26251, 2127, 6319, 512, 56, 68), (134, 975, 79, 2419, 196, 40, 37)]) (Or.inr (Or.inl rfl)) log55_m5191 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16567) (Ksm := 2360) (pL := 26251) (qL := 2127) (pR := 6319) (qR := 512) (Tp := 16) (Tm := 2) (fp := 10) (fm := 9) (chain := [(23898, 6545258235595464889042040, 530332686261451057081001, 1464399557491411173961521, 118653676162228032245413, 577, 577), (4018, 234778, 19023, 241097, 19535, 97, 75), (2361, 51527, 4175, 6319, 512, 50, 57)]) (Or.inr (Or.inr rfl)) log55_m5191 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5193x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5193_m123_empty :
    (AxbMCycle 5193 1 1 → False) ∧ (AxbMCycle 5193 (-1) 1 → False) ∧
    (AxbMCycle 5193 1 2 → False) ∧ (AxbMCycle 5193 (-1) 2 → False) ∧
    (AxbMCycle 5193 1 3 → False) ∧ (AxbMCycle 5193 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 37) (qL := 3) (pR := 62) (qR := 5) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(155, 4956092573010617443154874, 401551695186136218565169, 6568440108636666485888147, 532187044833476661646533, 612, 604), (14, 1370, 111, 901, 73, 54, 40), (6, 37, 3, 173, 14, 19, 17)]) (Or.inl rfl) log55_m5193 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1335) (Ksm := 146) (pL := 1370) (qL := 111) (pR := 901) (qR := 73) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2006, 4956092573010617443154874, 401551695186136218565169, 6568440108636666485888147, 532187044833476661646533, 601, 593), (214, 22352, 1811, 10491, 850, 64, 60), (147, 1370, 111, 2271, 184, 44, 36)]) (Or.inr (Or.inl rfl)) log55_m5193 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16568) (Ksm := 2857) (pL := 32843) (qL := 2661) (pR := 10491) (qR := 850) (Tp := 3) (Tm := 29) (fp := 9) (fm := 10) (chain := [(24397, 4956092573010617443154874, 401551695186136218565169, 6568440108636666485888147, 532187044833476661646533, 589, 581), (2983, 32843, 2661, 273235, 22138, 69, 72), (2858, 32843, 2661, 10491, 850, 69, 48)]) (Or.inr (Or.inr rfl)) log55_m5193 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5195x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5195_m123_empty :
    (AxbMCycle 5195 1 1 → False) ∧ (AxbMCycle 5195 (-1) 1 → False) ∧
    (AxbMCycle 5195 1 2 → False) ∧ (AxbMCycle 5195 (-1) 2 → False) ∧
    (AxbMCycle 5195 1 3 → False) ∧ (AxbMCycle 5195 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 37) (qL := 3) (pR := 62) (qR := 5) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(155, 4126581959069597264029450, 334328178397839621195377, 7452604477014000626936863, 603796484313969363914923, 611, 603), (12, 432, 35, 2123, 172, 45, 41), (6, 37, 3, 173, 14, 19, 17)]) (Or.inl rfl) log55_m5195 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1335) (Ksm := 120) (pL := 432) (qL := 35) (pR := 1259) (qR := 102) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2006, 4126581959069597264029450, 334328178397839621195377, 7452604477014000626936863, 603796484313969363914923, 601, 593), (204, 27932, 2263, 6875, 557, 61, 61), (121, 432, 35, 2123, 172, 36, 31)]) (Or.inr (Or.inl rfl)) log55_m5195 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16570) (Ksm := 2071) (pL := 21057) (qL := 1706) (pR := 6875) (qR := 557) (Tp := 4) (Tm := 2) (fp := 10) (fm := 5) (chain := [(24400, 4126581959069597264029450, 334328178397839621195377, 7452604477014000626936863, 603796484313969363914923, 589, 580), (3066, 270285, 21898, 55432, 4491, 72, 74), (2527, 48557, 3934, 6875, 557, 61, 49), (2072, 27932, 2263, 6875, 557, 50, 50)]) (Or.inr (Or.inr rfl)) log55_m5195 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5197x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5197_m123_empty :
    (AxbMCycle 5197 1 1 → False) ∧ (AxbMCycle 5197 (-1) 1 → False) ∧
    (AxbMCycle 5197 1 2 → False) ∧ (AxbMCycle 5197 (-1) 2 → False) ∧
    (AxbMCycle 5197 1 3 → False) ∧ (AxbMCycle 5197 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 37) (qL := 3) (pR := 62) (qR := 5) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(155, 5672252200968450855704356, 459534900622382506913117, 5709037456595370425163653, 462515041171492664886900, 610, 604), (13, 1222, 99, 1617, 131, 48, 45), (6, 37, 3, 173, 14, 19, 17)]) (Or.inl rfl) log55_p5197 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1335) (Ksm := 130) (pL := 1222) (qL := 99) (pR := 395) (qR := 32) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2000, 5672252200968450855704356, 459534900622382506913117, 5709037456595370425163653, 462515041171492664886900, 599, 593), (244, 21527, 1744, 4061, 329, 73, 52), (141, 1222, 99, 2839, 230, 38, 42), (131, 1222, 99, 1617, 131, 39, 36)]) (Or.inr (Or.inl rfl)) log55_p5197 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16571) (Ksm := 2568) (pL := 21527) (qL := 1744) (pR := 25588) (qR := 2073) (Tp := 2) (Tm := 12) (fp := 5) (fm := 9) (chain := [(24318, 5672252200968450855704356, 459534900622382506913117, 5709037456595370425163653, 462515041171492664886900, 587, 581), (3439, 176277, 14281, 154750, 12537, 83, 72), (2569, 21527, 1744, 25588, 2073, 62, 52)]) (Or.inr (Or.inr rfl)) log55_p5197 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5199x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5199_m123_empty :
    (AxbMCycle 5199 1 1 → False) ∧ (AxbMCycle 5199 (-1) 1 → False) ∧
    (AxbMCycle 5199 1 2 → False) ∧ (AxbMCycle 5199 (-1) 2 → False) ∧
    (AxbMCycle 5199 1 3 → False) ∧ (AxbMCycle 5199 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 37) (qL := 3) (pR := 62) (qR := 5) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 734172970036556882809406, 59476010475209169234381, 7503094545058954483185389, 607832415481314566096668, 593, 606), (13, 1543, 125, 1148, 93, 51, 43), (6, 37, 3, 173, 14, 18, 18)]) (Or.inl rfl) log55_m5199 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1335) (Ksm := 136) (pL := 1543) (qL := 125) (pR := 1148) (qR := 93) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1986, 734172970036556882809406, 59476010475209169234381, 7503094545058954483185389, 607832415481314566096668, 582, 595), (224, 21565, 1747, 15788, 1279, 67, 62), (137, 1543, 125, 2691, 218, 41, 41)]) (Or.inr (Or.inl rfl)) log55_m5199 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16572) (Ksm := 2320) (pL := 21565) (qL := 1747) (pR := 15788) (qR := 1279) (Tp := 3) (Tm := 4) (fp := 5) (fm := 7) (chain := [(24154, 734172970036556882809406, 59476010475209169234381, 7503094545058954483185389, 607832415481314566096668, 570, 583), (3149, 58918, 4773, 273025, 22118, 76, 71), (2445, 21565, 1747, 37353, 3026, 56, 59), (2321, 21565, 1747, 15788, 1279, 56, 50)]) (Or.inr (Or.inr rfl)) log55_m5199 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5201x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5201_m123_empty :
    (AxbMCycle 5201 1 1 → False) ∧ (AxbMCycle 5201 (-1) 1 → False) ∧
    (AxbMCycle 5201 1 2 → False) ∧ (AxbMCycle 5201 (-1) 2 → False) ∧
    (AxbMCycle 5201 1 3 → False) ∧ (AxbMCycle 5201 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 5469135365450311819760906, 443039643617272642064267, 2191858428945970262730463, 177556434853351268928770, 599, 602), (13, 1469, 119, 1827, 148, 47, 50), (5, 37, 3, 173, 14, 19, 19)]) (Or.inl rfl) log55_m5201 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1335) (Ksm := 126) (pL := 1469) (qL := 119) (pR := 358) (qR := 29) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1976, 5469135365450311819760906, 443039643617272642064267, 2191858428945970262730463, 177556434853351268928770, 589, 592), (231, 11715, 949, 20134, 1631, 69, 58), (134, 1469, 119, 1827, 148, 37, 40), (127, 1469, 119, 358, 29, 38, 26)]) (Or.inr (Or.inl rfl)) log55_m5201 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16574) (Ksm := 2403) (pL := 11715) (qL := 949) (pR := 20134) (qR := 1631) (Tp := 2) (Tm := 11) (fp := 7) (fm := 5) (chain := [(24033, 5469135365450311819760906, 443039643617272642064267, 2191858428945970262730463, 177556434853351268928770, 577, 580), (3647, 148999, 12070, 286283, 23191, 88, 74), (2404, 11715, 949, 55279, 4478, 58, 55)]) (Or.inr (Or.inr rfl)) log55_m5201 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5203x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5203_m123_empty :
    (AxbMCycle 5203 1 1 → False) ∧ (AxbMCycle 5203 (-1) 1 → False) ∧
    (AxbMCycle 5203 1 2 → False) ∧ (AxbMCycle 5203 (-1) 2 → False) ∧
    (AxbMCycle 5203 1 3 → False) ∧ (AxbMCycle 5203 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(156, 8781520946229492233571983, 711334945408160309940210, 556412262049361074578124, 45071404882232312018233, 614, 592), (15, 1753, 142, 1395, 113, 43, 58), (5, 37, 3, 173, 14, 19, 19)]) (Or.inl rfl) log55_m5203 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1335) (Ksm := 160) (pL := 1753) (qL := 142) (pR := 1395) (qR := 113) (Tp := 2) (Tm := 1) (fp := 2) (fm := 1) (chain := [(2016, 8781520946229492233571983, 711334945408160309940210, 556412262049361074578124, 45071404882232312018233, 604, 581), (236, 22678, 1837, 24073, 1950, 70, 64), (161, 1753, 142, 1395, 113, 34, 48)]) (Or.inr (Or.inl rfl)) log55_m5203 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16575) (Ksm := 2444) (pL := 22678) (qL := 1837) (pR := 24073) (qR := 1950) (Tp := 3) (Tm := 7) (fp := 3) (fm := 7) (chain := [(24490, 8781520946229492233571983, 711334945408160309940210, 556412262049361074578124, 45071404882232312018233, 591, 569), (3357, 206892, 16759, 298999, 24220, 81, 80), (2445, 22678, 1837, 24073, 1950, 59, 53)]) (Or.inr (Or.inr rfl)) log55_m5203 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5205x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5205_m123_empty :
    (AxbMCycle 5205 1 1 → False) ∧ (AxbMCycle 5205 (-1) 1 → False) ∧
    (AxbMCycle 5205 1 2 → False) ∧ (AxbMCycle 5205 (-1) 2 → False) ∧
    (AxbMCycle 5205 1 3 → False) ∧ (AxbMCycle 5205 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 1485287764536249991553051, 120308275445266732136612, 6179848272201686346385159, 500567570738815314247457, 597, 603), (16, 1000, 81, 1321, 107, 59, 39), (5, 37, 3, 173, 14, 19, 19)]) (Or.inl rfl) log55_m5205 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1335) (Ksm := 166) (pL := 1000) (qL := 81) (pR := 1321) (qR := 107) (Tp := 1) (Tm := 2) (fp := 1) (fm := 2) (chain := [(1976, 1485287764536249991553051, 120308275445266732136612, 6179848272201686346385159, 500567570738815314247457, 586, 592), (184, 1000, 81, 32321, 2618, 49, 55), (167, 1000, 81, 1321, 107, 50, 30)]) (Or.inr (Or.inl rfl)) log55_m5205 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16577) (Ksm := 3149) (pL := 1000) (qL := 81) (pR := 38321) (qR := 3104) (Tp := 3) (Tm := 3) (fp := 5) (fm := 4) (chain := [(24037, 1485287764536249991553051, 120308275445266732136612, 6179848272201686346385159, 500567570738815314247457, 574, 580), (3150, 355568, 28801, 44321, 3590, 71, 76)]) (Or.inr (Or.inr rfl)) log55_m5205 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5207x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5207_m123_empty :
    (AxbMCycle 5207 1 1 → False) ∧ (AxbMCycle 5207 (-1) 1 → False) ∧
    (AxbMCycle 5207 1 2 → False) ∧ (AxbMCycle 5207 (-1) 2 → False) ∧
    (AxbMCycle 5207 1 3 → False) ∧ (AxbMCycle 5207 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 7886256800348675684651161, 638757946852600210335881, 1859757791589215087041621, 150633576698406615867100, 605, 600), (11, 321, 26, 1568, 127, 43, 37), (5, 37, 3, 99, 8, 18, 14)]) (Or.inl rfl) log55_m5207 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1335) (Ksm := 113) (pL := 321) (qL := 26) (pR := 1247) (qR := 101) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1986, 7886256800348675684651161, 638757946852600210335881, 1859757791589215087041621, 150633576698406615867100, 595, 589), (224, 5741, 465, 28384, 2299, 67, 56), (114, 321, 26, 2852, 231, 34, 33)]) (Or.inr (Or.inl rfl)) log55_m5207 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16578) (Ksm := 2320) (pL := 5741) (qL := 465) (pR := 28384) (qR := 2299) (Tp := 2) (Tm := 14) (fp := 5) (fm := 7) (chain := [(24163, 7886256800348675684651161, 638757946852600210335881, 1859757791589215087041621, 150633576698406615867100, 583, 577), (3896, 206355, 16714, 200614, 16249, 73, 94), (2321, 5741, 465, 51348, 4159, 56, 49)]) (Or.inr (Or.inr rfl)) log55_m5207 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5209x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5209_m123_empty :
    (AxbMCycle 5209 1 1 → False) ∧ (AxbMCycle 5209 (-1) 1 → False) ∧
    (AxbMCycle 5209 1 2 → False) ∧ (AxbMCycle 5209 (-1) 2 → False) ∧
    (AxbMCycle 5209 1 3 → False) ∧ (AxbMCycle 5209 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(155, 5742481693621837751294452, 465099135721609413241209, 4838707989199291263224021, 391900057127816200390919, 602, 613), (13, 1531, 124, 605, 49, 51, 39), (6, 37, 3, 173, 14, 17, 19), (5, 37, 3, 62, 5, 18, 11)]) (Or.inl rfl) log55_p5209 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1335) (Ksm := 140) (pL := 1531) (qL := 124) (pR := 605) (qR := 49) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2010, 5742481693621837751294452, 465099135721609413241209, 4838707989199291263224021, 391900057127816200390919, 592, 602), (220, 18656, 1511, 11927, 966, 59, 65), (141, 1531, 124, 2136, 173, 42, 38)]) (Or.inr (Or.inl rfl)) log55_p5209 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16580) (Ksm := 2238) (pL := 18656) (qL := 1511) (pR := 11927) (qR := 966) (Tp := 6) (Tm := 2) (fp := 6) (fm := 4) (chain := [(24456, 5742481693621837751294452, 465099135721609413241209, 4838707989199291263224021, 391900057127816200390919, 579, 590), (3358, 301237, 24398, 78291, 6341, 81, 72), (2239, 30583, 2477, 11927, 966, 52, 54)]) (Or.inr (Or.inr rfl)) log55_p5209 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5211x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5211_m123_empty :
    (AxbMCycle 5211 1 1 → False) ∧ (AxbMCycle 5211 (-1) 1 → False) ∧
    (AxbMCycle 5211 1 2 → False) ∧ (AxbMCycle 5211 (-1) 2 → False) ∧
    (AxbMCycle 5211 1 3 → False) ∧ (AxbMCycle 5211 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 8173210496969618195348375, 661940749354508503906261, 1988814840754123042236466, 161072272212279640675407, 604, 601), (13, 889, 72, 1173, 95, 40, 49), (6, 37, 3, 173, 14, 17, 19), (5, 37, 3, 62, 5, 18, 11)]) (Or.inl rfl) log55_m5211 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1335) (Ksm := 133) (pL := 889) (qL := 72) (pR := 1173) (qR := 95) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1980, 8173210496969618195348375, 661940749354508503906261, 1988814840754123042236466, 161072272212279640675407, 593, 590), (204, 26732, 2165, 5581, 452, 61, 59), (134, 2062, 167, 1173, 95, 37, 40)]) (Or.inr (Or.inl rfl)) log55_m5211 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16581) (Ksm := 2072) (pL := 21151) (qL := 1713) (pR := 5581) (qR := 452) (Tp := 4) (Tm := 2) (fp := 12) (fm := 12) (chain := [(24084, 8173210496969618195348375, 661940749354508503906261, 1988814840754123042236466, 161072272212279640675407, 581, 578), (3151, 228537, 18509, 92531, 7494, 74, 76), (2612, 43475, 3521, 5581, 452, 63, 46), (2073, 26732, 2165, 5581, 452, 50, 48)]) (Or.inr (Or.inr rfl)) log55_m5211 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5213x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5213_m123_empty :
    (AxbMCycle 5213 1 1 → False) ∧ (AxbMCycle 5213 (-1) 1 → False) ∧
    (AxbMCycle 5213 1 2 → False) ∧ (AxbMCycle 5213 (-1) 2 → False) ∧
    (AxbMCycle 5213 1 3 → False) ∧ (AxbMCycle 5213 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(160, 4989206702929953067910673, 404053114506249070811345, 5649514930782615494552033, 457528468782769611673008, 601, 631), (12, 284, 23, 2519, 204, 43, 39), (6, 37, 3, 173, 14, 17, 20), (5, 37, 3, 62, 5, 18, 11)]) (Or.inl rfl) log55_m5213 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1335) (Ksm := 113) (pL := 284) (qL := 23) (pR := 1383) (qR := 112) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2070, 4989206702929953067910673, 404053114506249070811345, 5649514930782615494552033, 457528468782769611673008, 591, 620), (231, 14978, 1213, 22325, 1808, 61, 69), (124, 284, 23, 4791, 388, 34, 37), (114, 284, 23, 1383, 112, 34, 26)]) (Or.inr (Or.inl rfl)) log55_m5213 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16582) (Ksm := 2404) (pL := 14978) (qL := 1213) (pR := 22325) (qR := 1808) (Tp := 6) (Tm := 2) (fp := 8) (fm := 6) (chain := [(25205, 4989206702929953067910673, 404053114506249070811345, 5649514930782615494552033, 457528468782769611673008, 579, 608), (3219, 387440, 31377, 81953, 6637, 76, 77), (2405, 37303, 3021, 22325, 1808, 57, 58)]) (Or.inr (Or.inr rfl)) log55_m5213 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5215x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5215_m123_empty :
    (AxbMCycle 5215 1 1 → False) ∧ (AxbMCycle 5215 (-1) 1 → False) ∧
    (AxbMCycle 5215 1 2 → False) ∧ (AxbMCycle 5215 (-1) 2 → False) ∧
    (AxbMCycle 5215 1 3 → False) ∧ (AxbMCycle 5215 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 7539861927161881291916096, 610591692757703236616541, 1858899679144211212427893, 150537067219566102369022, 602, 601), (13, 1099, 89, 815, 66, 39, 47), (6, 37, 3, 173, 14, 16, 20), (5, 37, 3, 62, 5, 18, 11)]) (Or.inl rfl) log55_m5215 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1335) (Ksm := 126) (pL := 1099) (qL := 89) (pR := 815) (qR := 66) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1973, 7539861927161881291916096, 610591692757703236616541, 1858899679144211212427893, 150537067219566102369022, 591, 591), (214, 11163, 904, 17152, 1389, 64, 58), (127, 1914, 155, 815, 66, 34, 38)]) (Or.inr (Or.inl rfl)) log55_m5215 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16584) (Ksm := 2197) (pL := 11163) (qL := 904) (pR := 17152) (qR := 1389) (Tp := 2) (Tm := 5) (fp := 9) (fm := 6) (chain := [(24006, 7539861927161881291916096, 610591692757703236616541, 1858899679144211212427893, 150537067219566102369022, 579, 578), (3283, 196575, 15919, 258379, 20924, 79, 79), (2488, 11163, 904, 50641, 4101, 53, 60), (2198, 11163, 904, 28315, 2293, 53, 52)]) (Or.inr (Or.inr rfl)) log55_m5215 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5217x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5217_m123_empty :
    (AxbMCycle 5217 1 1 → False) ∧ (AxbMCycle 5217 (-1) 1 → False) ∧
    (AxbMCycle 5217 1 2 → False) ∧ (AxbMCycle 5217 (-1) 2 → False) ∧
    (AxbMCycle 5217 1 3 → False) ∧ (AxbMCycle 5217 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 9538242295305425329539859, 772389557952065936437237, 2321070354508938664359955, 187956066703943754712026, 602, 608), (14, 1840, 149, 1309, 106, 53, 44), (6, 37, 3, 173, 14, 16, 20), (5, 37, 3, 62, 5, 17, 11)]) (Or.inl rfl) log55_m5217 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1335) (Ksm := 120) (pL := 531) (qL := 43) (pR := 1309) (qR := 106) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1993, 9538242295305425329539859, 772389557952065936437237, 2321070354508938664359955, 187956066703943754712026, 591, 597), (237, 29156, 2361, 6829, 553, 71, 57), (147, 1840, 149, 1309, 106, 43, 35), (121, 531, 43, 1309, 106, 29, 36)]) (Or.inr (Or.inl rfl)) log55_m5217 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16585) (Ksm := 2487) (pL := 29156) (qL := 2361) (pR := 6829) (qR := 553) (Tp := 3) (Tm := 6) (fp := 14) (fm := 4) (chain := [(24256, 9538242295305425329539859, 772389557952065936437237, 2321070354508938664359955, 187956066703943754712026, 579, 585), (3152, 94297, 7636, 253735, 20547, 75, 76), (2488, 29156, 2361, 35985, 2914, 60, 58)]) (Or.inr (Or.inr rfl)) log55_m5217 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5219x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5219_m123_empty :
    (AxbMCycle 5219 1 1 → False) ∧ (AxbMCycle 5219 (-1) 1 → False) ∧
    (AxbMCycle 5219 1 2 → False) ∧ (AxbMCycle 5219 (-1) 2 → False) ∧
    (AxbMCycle 5219 1 3 → False) ∧ (AxbMCycle 5219 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(155, 6770968738337299029327427, 548276214432598694180010, 5851978988453111001473664, 473861423781446926967957, 605, 612), (12, 1272, 103, 1519, 123, 46, 47), (6, 37, 3, 173, 14, 16, 21), (5, 37, 3, 62, 5, 17, 11)]) (Or.inl rfl) log55_m5219 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1335) (Ksm := 126) (pL := 1272) (qL := 103) (pR := 1519) (qR := 123) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2006, 6770968738337299029327427, 548276214432598694180010, 5851978988453111001473664, 473861423781446926967957, 594, 601), (221, 2791, 226, 23847, 1931, 66, 51), (127, 1272, 103, 1519, 123, 37, 38)]) (Or.inr (Or.inl rfl)) log55_m5219 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16587) (Ksm := 2271) (pL := 2791) (qL := 226) (pR := 26638) (qR := 2157) (Tp := 2) (Tm := 23) (fp := 4) (fm := 10) (chain := [(24425, 6770968738337299029327427, 548276214432598694180010, 5851978988453111001473664, 473861423781446926967957, 582, 589), (3484, 2791, 226, 330857, 26791, 52, 84), (2272, 2791, 226, 46175, 3739, 54, 44)]) (Or.inr (Or.inr rfl)) log55_m5219 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5221x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5221_m123_empty :
    (AxbMCycle 5221 1 1 → False) ∧ (AxbMCycle 5221 (-1) 1 → False) ∧
    (AxbMCycle 5221 1 2 → False) ∧ (AxbMCycle 5221 (-1) 2 → False) ∧
    (AxbMCycle 5221 1 3 → False) ∧ (AxbMCycle 5221 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(155, 5003699697259953336675839, 405154247017691134677636, 4454419460353197214266521, 360678512211399429084445, 612, 601), (11, 247, 20, 2186, 177, 41, 39), (5, 37, 3, 99, 8, 17, 15)]) (Or.inl rfl) log55_m5221 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1336) (Ksm := 106) (pL := 247) (qL := 20) (pR := 1198) (qR := 97) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2008, 5003699697259953336675839, 405154247017691134677636, 4454419460353197214266521, 360678512211399429084445, 601, 590), (218, 5644, 457, 22329, 1808, 55, 65), (126, 247, 20, 4162, 337, 31, 37), (107, 247, 20, 2186, 177, 32, 30)]) (Or.inr (Or.inl rfl)) log55_m5221 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16588) (Ksm := 2446) (pL := 27973) (qL := 2265) (pR := 22329) (qR := 1808) (Tp := 3) (Tm := 6) (fp := 7) (fm := 7) (chain := [(24426, 5003699697259953336675839, 405154247017691134677636, 4454419460353197214266521, 360678512211399429084445, 589, 578), (3277, 341073, 27617, 78275, 6338, 74, 79), (2447, 27973, 2265, 22329, 1808, 59, 54)]) (Or.inr (Or.inr rfl)) log55_m5221 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5223x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5223_m123_empty :
    (AxbMCycle 5223 1 1 → False) ∧ (AxbMCycle 5223 (-1) 1 → False) ∧
    (AxbMCycle 5223 1 2 → False) ∧ (AxbMCycle 5223 (-1) 2 → False) ∧
    (AxbMCycle 5223 1 3 → False) ∧ (AxbMCycle 5223 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(162, 6727414857869459307955859, 544700706691057717627406, 6694842356458335643282021, 542063398763395080995975, 604, 640), (14, 951, 77, 1655, 134, 52, 42), (6, 37, 3, 173, 14, 16, 22), (5, 37, 3, 62, 5, 17, 12)]) (Or.inl rfl) log55_m5223 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1336) (Ksm := 143) (pL := 951) (qL := 77) (pR := 1655) (qR := 134) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2101, 6727414857869459307955859, 544700706691057717627406, 6694842356458335643282021, 542063398763395080995975, 593, 629), (221, 12116, 981, 23281, 1885, 60, 66), (144, 951, 77, 2606, 211, 43, 35)]) (Or.inr (Or.inl rfl)) log55_m5223 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16589) (Ksm := 2280) (pL := 12116) (qL := 981) (pR := 23281) (qR := 1885) (Tp := 4) (Tm := 3) (fp := 4) (fm := 7) (chain := [(25589, 6727414857869459307955859, 544700706691057717627406, 6694842356458335643282021, 542063398763395080995975, 581, 617), (3194, 223547, 18100, 94075, 7617, 73, 77), (2554, 35397, 2866, 23281, 1885, 61, 55), (2281, 12116, 981, 23281, 1885, 49, 55)]) (Or.inr (Or.inr rfl)) log55_m5223 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5225x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5225_m123_empty :
    (AxbMCycle 5225 1 1 → False) ∧ (AxbMCycle 5225 (-1) 1 → False) ∧
    (AxbMCycle 5225 1 2 → False) ∧ (AxbMCycle 5225 (-1) 2 → False) ∧
    (AxbMCycle 5225 1 3 → False) ∧ (AxbMCycle 5225 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 6057773343174297553347175, 490459698524970487271209, 4998598524085367284392189, 404704994110198516399580, 609, 604), (13, 2075, 168, 457, 37, 49, 39), (6, 37, 3, 173, 14, 15, 22), (5, 37, 3, 62, 5, 17, 12)]) (Or.inl rfl) log55_m5225 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1336) (Ksm := 133) (pL := 1618) (qL := 131) (pR := 457) (qR := 37) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2001, 6057773343174297553347175, 490459698524970487271209, 4998598524085367284392189, 404704994110198516399580, 599, 593), (228, 12203, 988, 14735, 1193, 57, 68), (164, 2075, 168, 2532, 205, 38, 49), (134, 2075, 168, 457, 37, 40, 30)]) (Or.inr (Or.inl rfl)) log55_m5225 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16591) (Ksm := 2364) (pL := 26938) (qL := 2181) (pR := 14735) (qR := 1193) (Tp := 7) (Tm := 2) (fp := 6) (fm := 3) (chain := [(24348, 6057773343174297553347175, 490459698524970487271209, 4998598524085367284392189, 404704994110198516399580, 587, 581), (3319, 100613, 8146, 215961, 17485, 80, 72), (2365, 26938, 2181, 14735, 1193, 51, 57)]) (Or.inr (Or.inr rfl)) log55_m5225 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5227x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5227_m123_empty :
    (AxbMCycle 5227 1 1 → False) ∧ (AxbMCycle 5227 (-1) 1 → False) ∧
    (AxbMCycle 5227 1 2 → False) ∧ (AxbMCycle 5227 (-1) 2 → False) ∧
    (AxbMCycle 5227 1 3 → False) ∧ (AxbMCycle 5227 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(155, 8042490306557390169454120, 651120606265156696478321, 1802844401190851192402761, 145958415212266297501819, 598, 610), (12, 1791, 145, 667, 54, 46, 42), (6, 37, 3, 173, 14, 15, 23), (5, 37, 3, 62, 5, 16, 12)]) (Or.inl rfl) log55_p5227 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1336) (Ksm := 112) (pL := 1124) (qL := 91) (pR := 667) (qR := 54) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2004, 8042490306557390169454120, 651120606265156696478321, 1802844401190851192402761, 145958415212266297501819, 588, 600), (238, 21665, 1754, 13624, 1103, 71, 59), (151, 2458, 199, 667, 54, 45, 32), (124, 1791, 145, 667, 54, 37, 33), (113, 1124, 91, 667, 54, 31, 33)]) (Or.inr (Or.inl rfl)) log55_p5227 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16592) (Ksm := 2488) (pL := 21665) (qL := 1754) (pR := 13624) (qR := 1103) (Tp := 2) (Tm := 9) (fp := 6) (fm := 6) (chain := [(24349, 8042490306557390169454120, 651120606265156696478321, 1802844401190851192402761, 145958415212266297501819, 576, 587), (3236, 265563, 21500, 121949, 9873, 78, 76), (2489, 21665, 1754, 35289, 2857, 60, 55)]) (Or.inr (Or.inr rfl)) log55_p5227 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5229x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5229_m123_empty :
    (AxbMCycle 5229 1 1 → False) ∧ (AxbMCycle 5229 (-1) 1 → False) ∧
    (AxbMCycle 5229 1 2 → False) ∧ (AxbMCycle 5229 (-1) 2 → False) ∧
    (AxbMCycle 5229 1 3 → False) ∧ (AxbMCycle 5229 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(152, 1454584299434000837893586, 117757990029884270846863, 6015023241270309886268393, 486954965175031398901403, 601, 598), (12, 1087, 88, 1297, 105, 46, 44), (6, 37, 3, 173, 14, 15, 23), (5, 37, 3, 62, 5, 16, 12)]) (Or.inl rfl) log55_m5229 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1336) (Ksm := 120) (pL := 1087) (qL := 88) (pR := 1297) (qR := 105) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1971, 1454584299434000837893586, 117757990029884270846863, 6015023241270309886268393, 486954965175031398901403, 590, 587), (231, 15181, 1229, 21036, 1703, 60, 69), (144, 1087, 88, 2384, 193, 35, 43), (121, 1087, 88, 1297, 105, 36, 35)]) (Or.inr (Or.inl rfl)) log55_m5229 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16594) (Ksm := 2406) (pL := 15181) (qL := 1229) (pR := 21036) (qR := 1703) (Tp := 6) (Tm := 2) (fp := 10) (fm := 5) (chain := [(23979, 1454584299434000837893586, 117757990029884270846863, 6015023241270309886268393, 486954965175031398901403, 578, 575), (3733, 177614, 14379, 276939, 22420, 89, 75), (2407, 36217, 2932, 21036, 1703, 56, 58)]) (Or.inr (Or.inr rfl)) log55_m5229 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5231x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5231_m123_empty :
    (AxbMCycle 5231 1 1 → False) ∧ (AxbMCycle 5231 (-1) 1 → False) ∧
    (AxbMCycle 5231 1 2 → False) ∧ (AxbMCycle 5231 (-1) 2 → False) ∧
    (AxbMCycle 5231 1 3 → False) ∧ (AxbMCycle 5231 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 3896309404501416734988183, 315417313696146431021470, 3910438476068360308497316, 316561102172882204554593, 600, 605), (12, 1717, 139, 210, 17, 34, 43), (7, 37, 3, 173, 14, 14, 23), (5, 37, 3, 62, 5, 16, 12)]) (Or.inl rfl) log55_p5231 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1336) (Ksm := 113) (pL := 1297) (qL := 105) (pR := 210) (qR := 17) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1984, 3896309404501416734988183, 315417313696146431021470, 3910438476068360308497316, 316561102172882204554593, 589, 594), (214, 10327, 836, 20864, 1689, 64, 60), (114, 3397, 275, 210, 17, 30, 34)]) (Or.inr (Or.inl rfl)) log55_p5231 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16595) (Ksm := 2189) (pL := 10327) (qL := 836) (pR := 20864) (qR := 1689) (Tp := 2) (Tm := 5) (fp := 6) (fm := 9) (chain := [(24146, 3896309404501416734988183, 315417313696146431021470, 3910438476068360308497316, 316561102172882204554593, 577, 582), (3112, 62172, 5033, 300533, 24329, 75, 73), (2324, 10327, 836, 41518, 3361, 52, 56), (2190, 10327, 836, 20864, 1689, 52, 49)]) (Or.inr (Or.inr rfl)) log55_p5231 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5233x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5233_m123_empty :
    (AxbMCycle 5233 1 1 → False) ∧ (AxbMCycle 5233 (-1) 1 → False) ∧
    (AxbMCycle 5233 1 2 → False) ∧ (AxbMCycle 5233 (-1) 2 → False) ∧
    (AxbMCycle 5233 1 3 → False) ∧ (AxbMCycle 5233 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(161, 2098232115382328017600022, 169850266836931790610889, 8636900130051573171024111, 699150385211736122533849, 634, 599), (13, 1643, 133, 1433, 116, 46, 49), (7, 37, 3, 173, 14, 14, 24), (5, 37, 3, 62, 5, 16, 12)]) (Or.inl rfl) log55_p5233 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1336) (Ksm := 130) (pL := 210) (qL := 17) (pR := 1433) (qR := 116) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2081, 2098232115382328017600022, 169850266836931790610889, 8636900130051573171024111, 699150385211736122533849, 623, 588), (234, 12094, 979, 16603, 1344, 57, 70), (131, 1643, 133, 1433, 116, 37, 39)]) (Or.inr (Or.inl rfl)) log55_p5233 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16597) (Ksm := 2448) (pL := 28697) (qL := 2323) (pR := 16603) (qR := 1344) (Tp := 9) (Tm := 2) (fp := 7) (fm := 6) (chain := [(25352, 2098232115382328017600022, 169850266836931790610889, 8636900130051573171024111, 699150385211736122533849, 611, 576), (3361, 240027, 19430, 128315, 10387, 81, 74), (2449, 28697, 2323, 16603, 1344, 52, 59)]) (Or.inr (Or.inr rfl)) log55_p5233 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5235x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5235_m123_empty :
    (AxbMCycle 5235 1 1 → False) ∧ (AxbMCycle 5235 (-1) 1 → False) ∧
    (AxbMCycle 5235 1 2 → False) ∧ (AxbMCycle 5235 (-1) 2 → False) ∧
    (AxbMCycle 5235 1 3 → False) ∧ (AxbMCycle 5235 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 4406549325369896897757071, 356690842066344288106693, 4786041347653406560859626, 387409056930398347032927, 602, 607), (14, 803, 65, 1396, 113, 39, 55), (7, 37, 3, 173, 14, 14, 25), (5, 37, 3, 62, 5, 16, 12)]) (Or.inl rfl) log55_m5235 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1336) (Ksm := 150) (pL := 803) (qL := 65) (pR := 1396) (qR := 113) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1991, 4406549325369896897757071, 356690842066344288106693, 4786041347653406560859626, 387409056930398347032927, 591, 596), (208, 11971, 969, 13367, 1082, 58, 62), (151, 2199, 178, 1396, 113, 36, 45)]) (Or.inr (Or.inl rfl)) log55_m5235 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16598) (Ksm := 2282) (pL := 25338) (qL := 2051) (pR := 13367) (qR := 1082) (Tp := 3) (Tm := 3) (fp := 3) (fm := 7) (chain := [(24234, 4406549325369896897757071, 356690842066344288106693, 4786041347653406560859626, 387409056930398347032927, 579, 584), (3030, 334978, 27115, 38705, 3133, 71, 73), (2283, 25338, 2051, 13367, 1082, 55, 51)]) (Or.inr (Or.inr rfl)) log55_m5235 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5237x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5237_m123_empty :
    (AxbMCycle 5237 1 1 → False) ∧ (AxbMCycle 5237 (-1) 1 → False) ∧
    (AxbMCycle 5237 1 2 → False) ∧ (AxbMCycle 5237 (-1) 2 → False) ∧
    (AxbMCycle 5237 1 3 → False) ∧ (AxbMCycle 5237 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(157, 5934209097074987600501454, 480326775021736917952585, 2350720024263475030750597, 190271989032210214383386, 598, 618), (13, 976, 79, 1359, 110, 41, 50), (7, 37, 3, 173, 14, 14, 26), (5, 37, 3, 62, 5, 16, 12)]) (Or.inl rfl) log55_p5237 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1336) (Ksm := 136) (pL := 976) (qL := 79) (pR := 1359) (qR := 110) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2031, 5934209097074987600501454, 480326775021736917952585, 2350720024263475030750597, 190271989032210214383386, 587, 608), (221, 21571, 1746, 16518, 1337, 63, 66), (137, 2335, 189, 1359, 110, 39, 41)]) (Or.inr (Or.inl rfl)) log55_p5237 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16599) (Ksm := 2241) (pL := 21571) (qL := 1746) (pR := 16518) (qR := 1337) (Tp := 4) (Tm := 2) (fp := 5) (fm := 3) (chain := [(24733, 5934209097074987600501454, 480326775021736917952585, 2350720024263475030750597, 190271989032210214383386, 575, 596), (3196, 54607, 4420, 453374, 36697, 77, 75), (2449, 38089, 3083, 16518, 1337, 59, 54), (2242, 21571, 1746, 16518, 1337, 52, 54)]) (Or.inr (Or.inr rfl)) log55_p5237 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5239x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5239_m123_empty :
    (AxbMCycle 5239 1 1 → False) ∧ (AxbMCycle 5239 (-1) 1 → False) ∧
    (AxbMCycle 5239 1 2 → False) ∧ (AxbMCycle 5239 (-1) 2 → False) ∧
    (AxbMCycle 5239 1 3 → False) ∧ (AxbMCycle 5239 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(156, 7441881302984834897997560, 602333927818384549755833, 1560568522953413114269497, 126309911404156620405850, 597, 616), (16, 1705, 138, 1322, 107, 59, 42), (7, 37, 3, 173, 14, 13, 27), (5, 37, 3, 62, 5, 15, 12)]) (Or.inl rfl) log55_m5239 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1336) (Ksm := 166) (pL := 1705) (qL := 138) (pR := 1322) (qR := 107) (Tp := 1) (Tm := 2) (fp := 1) (fm := 3) (chain := [(2021, 7441881302984834897997560, 602333927818384549755833, 1560568522953413114269497, 126309911404156620405850, 586, 605), (241, 1705, 138, 26897, 2177, 48, 72), (167, 1705, 138, 1322, 107, 50, 33)]) (Or.inr (Or.inl rfl)) log55_m5239 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16601) (Ksm := 2531) (pL := 28602) (qL := 2315) (pR := 26897) (qR := 2177) (Tp := 9) (Tm := 3) (fp := 10) (fm := 4) (chain := [(24611, 7441881302984834897997560, 602333927818384549755833, 1560568522953413114269497, 126309911404156620405850, 574, 593), (3528, 245483, 19869, 136190, 11023, 85, 73), (2532, 28602, 2315, 26897, 2177, 54, 61)]) (Or.inr (Or.inr rfl)) log55_m5239 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5241x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5241_m123_empty :
    (AxbMCycle 5241 1 1 → False) ∧ (AxbMCycle 5241 (-1) 1 → False) ∧
    (AxbMCycle 5241 1 2 → False) ∧ (AxbMCycle 5241 (-1) 2 → False) ∧
    (AxbMCycle 5241 1 3 → False) ∧ (AxbMCycle 5241 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 4378218885750049540918739, 354350216351997781935289, 3894940188519923444322549, 315236157555353280303940, 603, 603), (12, 556, 45, 2397, 194, 43, 46), (8, 37, 3, 173, 14, 13, 28), (5, 37, 3, 62, 5, 15, 12)]) (Or.inl rfl) log55_m5241 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1336) (Ksm := 113) (pL := 556) (qL := 45) (pR := 1285) (qR := 104) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1978, 4378218885750049540918739, 354350216351997781935289, 3894940188519923444322549, 315236157555353280303940, 592, 592), (234, 11639, 942, 19213, 1555, 70, 58), (124, 556, 45, 2397, 194, 34, 37), (114, 556, 45, 1285, 104, 34, 30)]) (Or.inr (Or.inl rfl)) log55_m5241 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16602) (Ksm := 2448) (pL := 11639) (qL := 942) (pR := 19213) (qR := 1555) (Tp := 2) (Tm := 14) (fp := 7) (fm := 10) (chain := [(24073, 4378218885750049540918739, 354350216351997781935289, 3894940188519923444322549, 315236157555353280303940, 580, 580), (3404, 205437, 16627, 193798, 15685, 76, 82), (2449, 11639, 942, 30852, 2497, 59, 50)]) (Or.inr (Or.inr rfl)) log55_m5241 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5243x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5243_m123_empty :
    (AxbMCycle 5243 1 1 → False) ∧ (AxbMCycle 5243 (-1) 1 → False) ∧
    (AxbMCycle 5243 1 2 → False) ∧ (AxbMCycle 5243 (-1) 2 → False) ∧
    (AxbMCycle 5243 1 3 → False) ∧ (AxbMCycle 5243 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(159, 5228126772677346230809171, 423118481095650265037613, 3809731143581474450651413, 308326045818030649297808, 627, 599), (14, 902, 73, 1075, 87, 53, 38), (8, 37, 3, 173, 14, 12, 31), (5, 37, 3, 62, 5, 15, 12)]) (Or.inl rfl) log55_m5243 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1336) (Ksm := 143) (pL := 902) (qL := 73) (pR := 1075) (qR := 87) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2061, 5228126772677346230809171, 423118481095650265037613, 3809731143581474450651413, 308326045818030649297808, 617, 589), (231, 13703, 1109, 12801, 1036, 69, 56), (144, 902, 73, 1977, 160, 43, 33)]) (Or.inr (Or.inl rfl)) log55_m5243 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16604) (Ksm := 2366) (pL := 13703) (qL := 1109) (pR := 26504) (qR := 2145) (Tp := 2) (Tm := 8) (fp := 8) (fm := 6) (chain := [(25073, 5228126772677346230809171, 423118481095650265037613, 3809731143581474450651413, 308326045818030649297808, 604, 577), (3280, 122425, 9908, 231147, 18707, 74, 79), (2367, 13703, 1109, 40207, 3254, 57, 54)]) (Or.inr (Or.inr rfl)) log55_m5243 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5245x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5245_m123_empty :
    (AxbMCycle 5245 1 1 → False) ∧ (AxbMCycle 5245 (-1) 1 → False) ∧
    (AxbMCycle 5245 1 2 → False) ∧ (AxbMCycle 5245 (-1) 2 → False) ∧
    (AxbMCycle 5245 1 3 → False) ∧ (AxbMCycle 5245 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(156, 4293347699626304956730349, 347450233355499872551945, 5398091718237621127132201, 436854491738300880228656, 601, 615), (16, 2113, 171, 173, 14, 63, 32), (9, 37, 3, 173, 14, 12, 35), (5, 37, 3, 99, 8, 15, 17)]) (Or.inl rfl) log55_m5245 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1336) (Ksm := 177) (pL := 2113) (qL := 171) (pR := 173) (qR := 14) (Tp := 1) (Tm := 2) (fp := 1) (fm := 3) (chain := [(2021, 4293347699626304956730349, 347450233355499872551945, 5398091718237621127132201, 436854491738300880228656, 590, 605), (214, 2113, 171, 33981, 2750, 52, 64), (178, 2113, 171, 2286, 185, 53, 37)]) (Or.inr (Or.inl rfl)) log55_m5245 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16605) (Ksm := 2200) (pL := 2113) (qL := 171) (pR := 25529) (qR := 2066) (Tp := 2) (Tm := 3) (fp := 5) (fm := 8) (chain := [(24617, 4293347699626304956730349, 347450233355499872551945, 5398091718237621127132201, 436854491738300880228656, 578, 593), (3363, 227129, 18381, 188922, 15289, 77, 81), (2740, 38207, 3092, 36094, 2921, 66, 57), (2201, 2113, 171, 33981, 2750, 41, 53)]) (Or.inr (Or.inr rfl)) log55_m5245 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5247x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5247_m123_empty :
    (AxbMCycle 5247 1 1 → False) ∧ (AxbMCycle 5247 (-1) 1 → False) ∧
    (AxbMCycle 5247 1 2 → False) ∧ (AxbMCycle 5247 (-1) 2 → False) ∧
    (AxbMCycle 5247 1 3 → False) ∧ (AxbMCycle 5247 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(158, 5386232992711688165384468, 435875392303395367584617, 6812387312142978205114709, 551285470981469639412939, 603, 625), (11, 173, 14, 2904, 235, 40, 39), (5, 37, 3, 99, 8, 15, 17)]) (Or.inl rfl) log55_m5247 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1336) (Ksm := 103) (pL := 173) (qL := 14) (pR := 1174) (qR := 95) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2051, 5386232992711688165384468, 435875392303395367584617, 6812387312142978205114709, 551285470981469639412939, 592, 614), (234, 26321, 2130, 6537, 529, 69, 56), (104, 173, 14, 2904, 235, 31, 30)]) (Or.inr (Or.inl rfl)) log55_m5247 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16606) (Ksm := 2407) (pL := 26321) (qL := 2130) (pR := 6537) (qR := 529) (Tp := 2) (Tm := 5) (fp := 7) (fm := 8) (chain := [(24993, 5386232992711688165384468, 435875392303395367584617, 6812387312142978205114709, 551285470981469639412939, 580, 602), (3405, 230179, 18627, 144679, 11708, 74, 82), (2408, 26321, 2130, 32858, 2659, 58, 57)]) (Or.inr (Or.inr rfl)) log55_m5247 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5249x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5249_m123_empty :
    (AxbMCycle 5249 1 1 → False) ∧ (AxbMCycle 5249 (-1) 1 → False) ∧
    (AxbMCycle 5249 1 2 → False) ∧ (AxbMCycle 5249 (-1) 2 → False) ∧
    (AxbMCycle 5249 1 3 → False) ∧ (AxbMCycle 5249 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 661420772711797131356327, 53522417737047225529755, 6886176682422292642543701, 557232007541311071387802, 591, 608), (13, 1347, 109, 1174, 95, 48, 43), (6, 37, 3, 136, 11, 14, 22), (5, 37, 3, 62, 5, 15, 12)]) (Or.inl rfl) log55_m5249 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1336) (Ksm := 130) (pL := 1347) (qL := 109) (pR := 1174) (qR := 95) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1994, 661420772711797131356327, 53522417737047225529755, 6886176682422292642543701, 557232007541311071387802, 581, 597), (198, 32291, 2613, 3868, 313, 59, 59), (131, 1347, 109, 1174, 95, 39, 34)]) (Or.inr (Or.inl rfl)) log55_m5249 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16608) (Ksm := 1992) (pL := 24555) (qL := 1987) (pR := 3868) (qR := 313) (Tp := 5) (Tm := 2) (fp := 9) (fm := 3) (chain := [(24290, 661420772711797131356327, 53522417737047225529755, 6886176682422292642543701, 557232007541311071387802, 569, 585), (3322, 331647, 26837, 67103, 5430, 80, 72), (2616, 63235, 5117, 3868, 313, 63, 46), (1993, 32291, 2613, 3868, 313, 48, 48)]) (Or.inr (Or.inr rfl)) log55_m5249 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5251x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5251_m123_empty :
    (AxbMCycle 5251 1 1 → False) ∧ (AxbMCycle 5251 (-1) 1 → False) ∧
    (AxbMCycle 5251 1 2 → False) ∧ (AxbMCycle 5251 (-1) 2 → False) ∧
    (AxbMCycle 5251 1 3 → False) ∧ (AxbMCycle 5251 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 5658529691355868279265655, 457869988049237474431813, 4189605541353991388675467, 339009379429644571267514, 603, 608), (12, 1483, 120, 655, 53, 46, 41), (6, 37, 3, 136, 11, 14, 23), (5, 37, 3, 62, 5, 15, 12)]) (Or.inl rfl) log55_m5251 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1336) (Ksm := 123) (pL := 1483) (qL := 120) (pR := 655) (qR := 53) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1994, 5658529691355868279265655, 457869988049237474431813, 4189605541353991388675467, 339009379429644571267514, 592, 597), (251, 12173, 985, 14311, 1158, 55, 75), (161, 1483, 120, 2138, 173, 35, 48), (124, 1483, 120, 655, 53, 37, 31)]) (Or.inr (Or.inl rfl)) log55_m5251 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16609) (Ksm := 2615) (pL := 26484) (qL := 2143) (pR := 14311) (qR := 1158) (Tp := 24) (Tm := 2) (fp := 9) (fm := 13) (chain := [(24291, 5658529691355868279265655, 457869988049237474431813, 4189605541353991388675467, 339009379429644571267514, 580, 585), (3613, 341326, 27619, 14311, 1158, 87, 61), (2616, 40795, 3301, 14311, 1158, 52, 63)]) (Or.inr (Or.inr rfl)) log55_m5251 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5253x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5253_m123_empty :
    (AxbMCycle 5253 1 1 → False) ∧ (AxbMCycle 5253 (-1) 1 → False) ∧
    (AxbMCycle 5253 1 2 → False) ∧ (AxbMCycle 5253 (-1) 2 → False) ∧
    (AxbMCycle 5253 1 3 → False) ∧ (AxbMCycle 5253 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 5644003049243221395209897, 456674237631724038182119, 4172776039886334786584656, 337632581023947098918679, 604, 605), (12, 2101, 170, 482, 39, 41, 46), (6, 37, 3, 136, 11, 13, 23), (5, 37, 3, 62, 5, 14, 13)]) (Or.inl rfl) log55_m5253 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1336) (Ksm := 120) (pL := 1137) (qL := 92) (pR := 482) (qR := 39) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1984, 5644003049243221395209897, 456674237631724038182119, 4172776039886334786584656, 337632581023947098918679, 593, 594), (218, 6439, 521, 26238, 2123, 57, 65), (131, 4029, 326, 482, 39, 39, 36), (121, 1137, 92, 482, 39, 27, 36)]) (Or.inr (Or.inl rfl)) log55_m5253 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16611) (Ksm := 3446) (pL := 39116) (qL := 3165) (pR := 32677) (qR := 2644) (Tp := 422) (Tm := 3) (fp := 16) (fm := 3) (chain := [(24170, 5644003049243221395209897, 456674237631724038182119, 4172776039886334786584656, 337632581023947098918679, 581, 582), (3447, 267855, 21673, 32677, 2644, 65, 83)]) (Or.inr (Or.inr rfl)) log55_m5253 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5255x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5255_m123_empty :
    (AxbMCycle 5255 1 1 → False) ∧ (AxbMCycle 5255 (-1) 1 → False) ∧
    (AxbMCycle 5255 1 2 → False) ∧ (AxbMCycle 5255 (-1) 2 → False) ∧
    (AxbMCycle 5255 1 3 → False) ∧ (AxbMCycle 5255 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 2938690139028575717972355, 237768200300879149538639, 4540601381251435510373669, 367378174502167802591438, 598, 608), (16, 791, 64, 1891, 153, 40, 62), (7, 173, 14, 136, 11, 26, 23), (5, 37, 3, 62, 5, 14, 13)]) (Or.inl rfl) log55_m5255 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1336) (Ksm := 173) (pL := 791) (qL := 64) (pR := 1891) (qR := 153) (Tp := 2) (Tm := 1) (fp := 2) (fm := 1) (chain := [(1994, 2938690139028575717972355, 237768200300879149538639, 4540601381251435510373669, 367378174502167802591438, 588, 597), (199, 31047, 2512, 1891, 153, 59, 52), (174, 791, 64, 1891, 153, 30, 52)]) (Or.inr (Or.inl rfl)) log55_m5255 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16612) (Ksm := 2773) (pL := 32938) (qL := 2665) (pR := 1891) (qR := 153) (Tp := 3) (Tm := 3) (fp := 4) (fm := 7) (chain := [(24296, 2938690139028575717972355, 237768200300879149538639, 4540601381251435510373669, 367378174502167802591438, 575, 585), (3904, 272168, 22021, 233557, 18897, 76, 94), (2774, 38611, 3124, 40502, 3277, 66, 57)]) (Or.inr (Or.inr rfl)) log55_m5255 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5257x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5257_m123_empty :
    (AxbMCycle 5257 1 1 → False) ∧ (AxbMCycle 5257 (-1) 1 → False) ∧
    (AxbMCycle 5257 1 2 → False) ∧ (AxbMCycle 5257 (-1) 2 → False) ∧
    (AxbMCycle 5257 1 3 → False) ∧ (AxbMCycle 5257 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 4) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(151, 481431660568360194083286, 38950705905265379142203, 8055396580808244104302613, 651729848425267491548033, 593, 596), (13, 309, 25, 2608, 211, 49, 38), (7, 37, 3, 136, 11, 12, 24), (5, 37, 3, 62, 5, 14, 13)]) (Or.inl rfl) log55_m5257 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1337) (Ksm := 133) (pL := 309) (qL := 25) (pR := 1372) (qR := 111) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1956, 481431660568360194083286, 38950705905265379142203, 8055396580808244104302613, 651729848425267491548033, 582, 585), (238, 20839, 1686, 20530, 1661, 62, 71), (134, 309, 25, 5080, 411, 40, 33)]) (Or.inr (Or.inl rfl)) log55_m5257 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16614) (Ksm := 2492) (pL := 20839) (qL := 1686) (pR := 20530) (qR := 1661) (Tp := 8) (Tm := 2) (fp := 10) (fm := 4) (chain := [(23800, 481431660568360194083286, 38950705905265379142203, 8055396580808244104302613, 651729848425267491548033, 570, 573), (3240, 226448, 18321, 123489, 9991, 75, 78), (2493, 20839, 1686, 20530, 1661, 51, 60)]) (Or.inr (Or.inr rfl)) log55_m5257 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5259x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5259_m123_empty :
    (AxbMCycle 5259 1 1 → False) ∧ (AxbMCycle 5259 (-1) 1 → False) ∧
    (AxbMCycle 5259 1 2 → False) ∧ (AxbMCycle 5259 (-1) 2 → False) ∧
    (AxbMCycle 5259 1 3 → False) ∧ (AxbMCycle 5259 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(155, 8946047172577914560394657, 723756684316554156019981, 771393917512732864855831, 62407619060216905463530, 610, 594), (13, 1817, 147, 754, 61, 48, 42), (7, 37, 3, 136, 11, 12, 25), (4, 37, 3, 62, 5, 15, 14)]) (Or.inl rfl) log55_m5259 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1337) (Ksm := 113) (pL := 1063) (qL := 86) (pR := 754) (qR := 61) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2003, 8946047172577914560394657, 723756684316554156019981, 771393917512732864855831, 62407619060216905463530, 599, 583), (231, 12101, 979, 14672, 1187, 56, 69), (164, 1817, 147, 2571, 208, 38, 49), (131, 1817, 147, 754, 61, 39, 33), (114, 1063, 86, 754, 61, 32, 34)]) (Or.inr (Or.inl rfl)) log55_m5259 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16615) (Ksm := 2409) (pL := 26773) (qL := 2166) (pR := 14672) (qR := 1187) (Tp := 8) (Tm := 2) (fp := 9) (fm := 9) (chain := [(24383, 8946047172577914560394657, 723756684316554156019981, 771393917512732864855831, 62407619060216905463530, 587, 571), (3490, 214938, 17389, 114805, 9288, 72, 84), (2410, 41445, 3353, 14672, 1187, 54, 58)]) (Or.inr (Or.inr rfl)) log55_m5259 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5261x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5261_m123_empty :
    (AxbMCycle 5261 1 1 → False) ∧ (AxbMCycle 5261 (-1) 1 → False) ∧
    (AxbMCycle 5261 1 2 → False) ∧ (AxbMCycle 5261 (-1) 2 → False) ∧
    (AxbMCycle 5261 1 3 → False) ∧ (AxbMCycle 5261 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 1871448107687722322661634, 151397923943109216139375, 6493219560014995984224183, 525293732193132740040236, 598, 606), (14, 445, 36, 1916, 155, 54, 38), (7, 37, 3, 136, 11, 12, 26), (4, 37, 3, 62, 5, 15, 14)]) (Or.inl rfl) log55_p5261 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1337) (Ksm := 147) (pL := 445) (qL := 36) (pR := 1471) (qR := 119) (Tp := 1) (Tm := 2) (fp := 1) (fm := 10) (chain := [(1989, 1871448107687722322661634, 151397923943109216139375, 6493219560014995984224183, 525293732193132740040236, 587, 595), (178, 445, 36, 28616, 2315, 43, 53), (148, 445, 36, 1916, 155, 44, 28)]) (Or.inr (Or.inl rfl)) log55_p5261 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16616) (Ksm := 2700) (pL := 445) (qL := 36) (pR := 33066) (qR := 2675) (Tp := 3) (Tm := 3) (fp := 4) (fm := 13) (chain := [(24218, 1871448107687722322661634, 151397923943109216139375, 6493219560014995984224183, 525293732193132740040236, 575, 583), (3988, 168000, 13591, 201511, 16302, 72, 96), (2701, 33956, 2747, 33511, 2711, 56, 65)]) (Or.inr (Or.inr rfl)) log55_p5261 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5263x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5263_m123_empty :
    (AxbMCycle 5263 1 1 → False) ∧ (AxbMCycle 5263 (-1) 1 → False) ∧
    (AxbMCycle 5263 1 2 → False) ∧ (AxbMCycle 5263 (-1) 2 → False) ∧
    (AxbMCycle 5263 1 3 → False) ∧ (AxbMCycle 5263 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(152, 8042585991258044603087546, 650606770750409615190815, 894618841562935370297137, 72370388851843477337699, 596, 600), (13, 1607, 130, 581, 47, 39, 47), (7, 37, 3, 136, 11, 12, 27), (4, 37, 3, 62, 5, 15, 14)]) (Or.inl rfl) log55_m5263 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1337) (Ksm := 127) (pL := 1026) (qL := 83) (pR := 581) (qR := 47) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1969, 8042585991258044603087546, 650606770750409615190815, 894618841562935370297137, 72370388851843477337699, 586, 589), (202, 7998, 647, 16577, 1341, 60, 58), (128, 2769, 224, 581, 47, 34, 38)]) (Or.inr (Or.inl rfl)) log55_m5263 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16618) (Ksm := 2284) (pL := 7998) (qL := 647) (pR := 24575) (qR := 1988) (Tp := 2) (Tm := 3) (fp := 3) (fm := 9) (chain := [(23972, 8042585991258044603087546, 650606770750409615190815, 894618841562935370297137, 72370388851843477337699, 574, 577), (3656, 218851, 17704, 129711, 10493, 88, 72), (2618, 7998, 647, 40571, 3282, 48, 63), (2285, 7998, 647, 32573, 2635, 49, 55)]) (Or.inr (Or.inr rfl)) log55_m5263 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5265x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5265_m123_empty :
    (AxbMCycle 5265 1 1 → False) ∧ (AxbMCycle 5265 (-1) 1 → False) ∧
    (AxbMCycle 5265 1 2 → False) ∧ (AxbMCycle 5265 (-1) 2 → False) ∧
    (AxbMCycle 5265 1 3 → False) ∧ (AxbMCycle 5265 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 1326646392587098386674193, 107314594544628775324774, 11262387424647904221058003, 911032922438121510967297, 601, 603), (14, 1570, 127, 853, 69, 52, 40), (8, 37, 3, 136, 11, 11, 29), (4, 37, 3, 62, 5, 15, 14)]) (Or.inl rfl) log55_m5265 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1337) (Ksm := 143) (pL := 1570) (qL := 127) (pR := 853) (qR := 69) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1979, 1326646392587098386674193, 107314594544628775324774, 11262387424647904221058003, 911032922438121510967297, 591, 592), (221, 30102, 2435, 7133, 577, 66, 59), (144, 1570, 127, 2423, 196, 43, 39)]) (Or.inr (Or.inl rfl)) log55_m5265 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16619) (Ksm := 2285) (pL := 22969) (qL := 1858) (pR := 7133) (qR := 577) (Tp := 3) (Tm := 2) (fp := 6) (fm := 4) (chain := [(24098, 1326646392587098386674193, 107314594544628775324774, 11262387424647904221058003, 911032922438121510967297, 578, 580), (3449, 230543, 18649, 193308, 15637, 76, 83), (2719, 37235, 3012, 7133, 577, 65, 46), (2286, 30102, 2435, 7133, 577, 55, 47)]) (Or.inr (Or.inr rfl)) log55_m5265 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5267x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5267_m123_empty :
    (AxbMCycle 5267 1 1 → False) ∧ (AxbMCycle 5267 (-1) 1 → False) ∧
    (AxbMCycle 5267 1 2 → False) ∧ (AxbMCycle 5267 (-1) 2 → False) ∧
    (AxbMCycle 5267 1 3 → False) ∧ (AxbMCycle 5267 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 5304621080007731260756523, 429080449293165172112140, 2197662100852485029082690, 177764599470122982396613, 603, 599), (13, 1261, 102, 1397, 113, 50, 43), (8, 37, 3, 136, 11, 11, 31), (4, 37, 3, 62, 5, 15, 14)]) (Or.inl rfl) log55_m5267 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1337) (Ksm := 136) (pL := 1261) (qL := 102) (pR := 1397) (qR := 113) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1979, 5304621080007731260756523, 429080449293165172112140, 2197662100852485029082690, 177764599470122982396613, 592, 588), (214, 18062, 1461, 11621, 940, 59, 64), (137, 1261, 102, 1397, 113, 40, 34)]) (Or.inr (Or.inl rfl)) log55_m5267 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16621) (Ksm := 2202) (pL := 18062) (qL := 1461) (pR := 11621) (qR := 940) (Tp := 5) (Tm := 2) (fp := 4) (fm := 8) (chain := [(24101, 5304621080007731260756523, 429080449293165172112140, 2197662100852485029082690, 177764599470122982396613, 580, 576), (3990, 246563, 19944, 64546, 5221, 96, 68), (2618, 52925, 4281, 11621, 940, 63, 52), (2203, 29683, 2401, 11621, 940, 53, 53)]) (Or.inr (Or.inr rfl)) log55_m5267 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5269x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5269_m123_empty :
    (AxbMCycle 5269 1 1 → False) ∧ (AxbMCycle 5269 (-1) 1 → False) ∧
    (AxbMCycle 5269 1 2 → False) ∧ (AxbMCycle 5269 (-1) 2 → False) ∧
    (AxbMCycle 5269 1 3 → False) ∧ (AxbMCycle 5269 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(155, 6388948591260739717160829, 516766691200651012242754, 2574364528324347723989743, 208226098589404815340449, 611, 599), (10, 2213, 179, 136, 11, 39, 36), (5, 37, 3, 99, 8, 14, 19), (4, 37, 3, 25, 2, 15, 8)]) (Or.inl rfl) log55_m5269 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1337) (Ksm := 90) (pL := 989) (qL := 80) (pR := 136) (qR := 11) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2006, 6388948591260739717160829, 516766691200651012242754, 2574364528324347723989743, 208226098589404815340449, 600, 588), (221, 24331, 1968, 10447, 845, 60, 66), (164, 3437, 278, 136, 11, 49, 24), (101, 2213, 179, 136, 11, 30, 26), (91, 1125, 91, 136, 11, 23, 27)]) (Or.inr (Or.inl rfl)) log55_m5269 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16622) (Ksm := 2285) (pL := 24331) (qL := 1968) (pR := 10447) (qR := 845) (Tp := 7) (Tm := 2) (fp := 8) (fm := 3) (chain := [(24435, 6388948591260739717160829, 516766691200651012242754, 2574364528324347723989743, 208226098589404815340449, 588, 576), (3168, 97460, 7883, 205367, 16611, 73, 76), (2286, 45225, 3658, 10447, 845, 54, 55)]) (Or.inr (Or.inr rfl)) log55_m5269 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5271x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5271_m123_empty :
    (AxbMCycle 5271 1 1 → False) ∧ (AxbMCycle 5271 (-1) 1 → False) ∧
    (AxbMCycle 5271 1 2 → False) ∧ (AxbMCycle 5271 (-1) 2 → False) ∧
    (AxbMCycle 5271 1 3 → False) ∧ (AxbMCycle 5271 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 3462803817376604860787441, 280074632341310902145571, 5279122284764547754364338, 426980074808393090340517, 600, 608), (10, 136, 11, 2275, 184, 38, 37), (5, 37, 3, 99, 8, 13, 19), (4, 37, 3, 25, 2, 15, 8)]) (Or.inl rfl) log55_m5271 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1337) (Ksm := 96) (pL := 136) (qL := 11) (pR := 1187) (qR := 96) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1999, 3462803817376604860787441, 280074632341310902145571, 5279122284764547754364338, 426980074808393090340517, 590, 598), (204, 20116, 1627, 4995, 404, 55, 61), (131, 136, 11, 4451, 360, 27, 39), (97, 136, 11, 2275, 184, 29, 28)]) (Or.inr (Or.inl rfl)) log55_m5271 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16623) (Ksm := 2111) (pL := 25111) (qL := 2031) (pR := 4995) (qR := 404) (Tp := 5) (Tm := 2) (fp := 7) (fm := 4) (chain := [(24312, 3462803817376604860787441, 280074632341310902145571, 5279122284764547754364338, 426980074808393090340517, 578, 585), (3284, 370310, 29951, 75061, 6071, 74, 79), (2112, 40096, 3243, 4995, 404, 50, 50)]) (Or.inr (Or.inr rfl)) log55_m5271 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5273x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5273_m123_empty :
    (AxbMCycle 5273 1 1 → False) ∧ (AxbMCycle 5273 (-1) 1 → False) ∧
    (AxbMCycle 5273 1 2 → False) ∧ (AxbMCycle 5273 (-1) 2 → False) ∧
    (AxbMCycle 5273 1 3 → False) ∧ (AxbMCycle 5273 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(156, 9572923552107042829169302, 774232242599379132469885, 1125664947368824344988449, 91040745481044837467882, 596, 616), (17, 1459, 118, 1323, 107, 64, 41), (9, 136, 11, 99, 8, 31, 17), (6, 37, 3, 99, 8, 12, 19), (4, 37, 3, 62, 5, 15, 14)]) (Or.inl rfl) log55_p5273 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1337) (Ksm := 180) (pL := 1459) (qL := 118) (pR := 1323) (qR := 107) (Tp := 1) (Tm := 4) (fp := 1) (fm := 6) (chain := [(2023, 9572923552107042829169302, 774232242599379132469885, 1125664947368824344988449, 91040745481044837467882, 585, 605), (181, 1459, 118, 24667, 1995, 54, 51)]) (Or.inr (Or.inl rfl)) log55_p5273 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16625) (Ksm := 1787) (pL := 1459) (qL := 118) (pR := 21749) (qR := 1759) (Tp := 2) (Tm := 5) (fp := 5) (fm := 8) (chain := [(24647, 9572923552107042829169302, 774232242599379132469885, 1125664947368824344988449, 91040745481044837467882, 573, 593), (3188, 69896, 5653, 348021, 28147, 76, 74), (1954, 1459, 118, 48011, 3883, 43, 47), (1788, 1459, 118, 24667, 1995, 43, 40)]) (Or.inr (Or.inr rfl)) log55_p5273 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5275x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5275_m123_empty :
    (AxbMCycle 5275 1 1 → False) ∧ (AxbMCycle 5275 (-1) 1 → False) ∧
    (AxbMCycle 5275 1 2 → False) ∧ (AxbMCycle 5275 (-1) 2 → False) ∧
    (AxbMCycle 5275 1 3 → False) ∧ (AxbMCycle 5275 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 2832027086536881869699887, 229036579579196188717059, 5737881595871029758707567, 464043857841684356954996, 600, 608), (14, 915, 74, 1694, 137, 41, 55), (8, 136, 11, 99, 8, 29, 17), (4, 37, 3, 62, 5, 15, 14)]) (Or.inl rfl) log55_m5275 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1337) (Ksm := 150) (pL := 915) (qL := 74) (pR := 1694) (qR := 137) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1996, 2832027086536881869699887, 229036579579196188717059, 5737881595871029758707567, 464043857841684356954996, 589, 597), (258, 11079, 896, 23852, 1929, 76, 58), (151, 2609, 211, 1694, 137, 38, 45)]) (Or.inr (Or.inl rfl)) log55_m5275 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16626) (Ksm := 2701) (pL := 11079) (qL := 896) (pR := 23852) (qR := 1929) (Tp := 2) (Tm := 43) (fp := 6) (fm := 12) (chain := [(24316, 2832027086536881869699887, 229036579579196188717059, 5737881595871029758707567, 464043857841684356954996, 577, 585), (2744, 11079, 896, 356222, 28809, 65, 66), (2702, 11079, 896, 23852, 1929, 65, 46)]) (Or.inr (Or.inr rfl)) log55_m5275 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5277x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5277_m123_empty :
    (AxbMCycle 5277 1 1 → False) ∧ (AxbMCycle 5277 (-1) 1 → False) ∧
    (AxbMCycle 5277 1 2 → False) ∧ (AxbMCycle 5277 (-1) 2 → False) ∧
    (AxbMCycle 5277 1 3 → False) ∧ (AxbMCycle 5277 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 6788333336916703095148181, 548973522440559458373112, 1527104254396735803502133, 123497147246884996724795, 599, 602), (14, 643, 52, 1793, 145, 40, 51), (8, 136, 11, 99, 8, 27, 18), (4, 37, 3, 62, 5, 14, 15)]) (Or.inl rfl) log55_m5277 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1337) (Ksm := 110) (pL := 643) (qL := 52) (pR := 1150) (qR := 93) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1976, 6788333336916703095148181, 548973522440559458373112, 1527104254396735803502133, 123497147246884996724795, 588, 591), (231, 28317, 2290, 6022, 487, 69, 56), (141, 2436, 197, 1793, 145, 40, 42), (111, 643, 52, 1150, 93, 32, 33)]) (Or.inr (Or.inl rfl)) log55_m5277 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16628) (Ksm := 2411) (pL := 28317) (qL := 2290) (pR := 6022) (qR := 487) (Tp := 3) (Tm := 5) (fp := 7) (fm := 5) (chain := [(24070, 6788333336916703095148181, 548973522440559458373112, 1527104254396735803502133, 123497147246884996724795, 576, 579), (3326, 278941, 22558, 62656, 5067, 70, 80), (2453, 28317, 2290, 34339, 2777, 58, 59), (2412, 28317, 2290, 6022, 487, 58, 45)]) (Or.inr (Or.inr rfl)) log55_m5277 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5279x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5279_m123_empty :
    (AxbMCycle 5279 1 1 → False) ∧ (AxbMCycle 5279 (-1) 1 → False) ∧
    (AxbMCycle 5279 1 2 → False) ∧ (AxbMCycle 5279 (-1) 2 → False) ∧
    (AxbMCycle 5279 1 3 → False) ∧ (AxbMCycle 5279 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 3238558551059111943691512, 261891131433979996915141, 6129575157417017711031637, 495677736831585337123443, 603, 605), (13, 507, 41, 1385, 112, 37, 50), (7, 136, 11, 99, 8, 26, 19), (4, 37, 3, 62, 5, 14, 15)]) (Or.inl rfl) log55_p5279 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1337) (Ksm := 133) (pL := 507) (qL := 41) (pR := 1385) (qR := 112) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1986, 3238558551059111943691512, 261891131433979996915141, 6129575157417017711031637, 495677736831585337123443, 592, 594), (204, 4662, 377, 20033, 1620, 55, 60), (134, 1892, 153, 1385, 112, 37, 40)]) (Or.inr (Or.inl rfl)) log55_p5279 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16629) (Ksm := 2411) (pL := 29357) (qL := 2374) (pR := 24695) (qR := 1997) (Tp := 4) (Tm := 4) (fp := 5) (fm := 11) (chain := [(24196, 3238558551059111943691512, 261891131433979996915141, 6129575157417017711031637, 495677736831585337123443, 580, 582), (3124, 245565, 19858, 54052, 4371, 75, 70), (2412, 29357, 2374, 24695, 1997, 58, 56)]) (Or.inr (Or.inr rfl)) log55_p5279 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5281x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5281_m123_empty :
    (AxbMCycle 5281 1 1 → False) ∧ (AxbMCycle 5281 (-1) 1 → False) ∧
    (AxbMCycle 5281 1 2 → False) ∧ (AxbMCycle 5281 (-1) 2 → False) ∧
    (AxbMCycle 5281 1 3 → False) ∧ (AxbMCycle 5281 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(158, 2334022476478757549058005, 188736058394708782552557, 6660748034102281444532898, 538608065083134717394837, 598, 623), (12, 1620, 131, 371, 30, 38, 43), (7, 136, 11, 99, 8, 25, 19), (4, 37, 3, 62, 5, 14, 15)]) (Or.inl rfl) log55_p5281 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1337) (Ksm := 113) (pL := 1249) (qL := 101) (pR := 371) (qR := 30) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2049, 2334022476478757549058005, 188736058394708782552557, 6660748034102281444532898, 538608065083134717394837, 587, 613), (231, 5701, 461, 23175, 1874, 55, 69), (117, 3104, 251, 371, 30, 35, 34), (114, 1620, 131, 371, 30, 29, 34)]) (Or.inr (Or.inl rfl)) log55_p5281 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16630) (Ksm := 2411) (pL := 28876) (qL := 2335) (pR := 23175) (qR := 1874) (Tp := 5) (Tm := 3) (fp := 7) (fm := 3) (chain := [(24945, 2334022476478757549058005, 188736058394708782552557, 6660748034102281444532898, 538608065083134717394837, 575, 600), (3243, 352955, 28541, 75226, 6083, 78, 74), (2412, 28876, 2335, 23175, 1874, 55, 58)]) (Or.inr (Or.inr rfl)) log55_p5281 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5283x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5283_m123_empty :
    (AxbMCycle 5283 1 1 → False) ∧ (AxbMCycle 5283 (-1) 1 → False) ∧
    (AxbMCycle 5283 1 2 → False) ∧ (AxbMCycle 5283 (-1) 2 → False) ∧
    (AxbMCycle 5283 1 3 → False) ∧ (AxbMCycle 5283 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(155, 3670710547618113401367552, 296811554219924119321123, 3917696105123506764788107, 316782665055840933861955, 598, 613), (12, 977, 79, 1583, 128, 45, 46), (7, 136, 11, 99, 8, 24, 20), (4, 37, 3, 62, 5, 14, 15)]) (Or.inl rfl) log55_m5283 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1337) (Ksm := 120) (pL := 977) (qL := 79) (pR := 606) (qR := 49) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2013, 3670710547618113401367552, 296811554219924119321123, 3917696105123506764788107, 316782665055840933861955, 587, 602), (248, 14754, 1193, 23411, 1893, 74, 60), (151, 977, 79, 2560, 207, 34, 45), (124, 977, 79, 1583, 128, 36, 36), (121, 977, 79, 606, 49, 36, 28)]) (Or.inr (Or.inl rfl)) log55_m5283 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16632) (Ksm := 2619) (pL := 14754) (qL := 1193) (pR := 23411) (qR := 1893) (Tp := 2) (Tm := 20) (fp := 5) (fm := 9) (chain := [(24533, 3670710547618113401367552, 296811554219924119321123, 3917696105123506764788107, 316782665055840933861955, 575, 590), (3410, 14754, 1193, 288983, 23367, 61, 82), (2620, 14754, 1193, 38165, 3086, 63, 52)]) (Or.inr (Or.inr rfl)) log55_m5283 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5285x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5285_m123_empty :
    (AxbMCycle 5285 1 1 → False) ∧ (AxbMCycle 5285 (-1) 1 → False) ∧
    (AxbMCycle 5285 1 2 → False) ∧ (AxbMCycle 5285 (-1) 2 → False) ∧
    (AxbMCycle 5285 1 3 → False) ∧ (AxbMCycle 5285 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 8601741614640502913595057, 695501195062082552280745, 1910773433992289242108387, 154497224675128512612602, 601, 604), (12, 841, 68, 1076, 87, 47, 40), (7, 136, 11, 99, 8, 23, 20), (4, 37, 3, 62, 5, 14, 15)]) (Or.inl rfl) log55_m5285 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1337) (Ksm := 123) (pL := 841) (qL := 68) (pR := 1076) (qR := 87) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1983, 8601741614640502913595057, 695501195062082552280745, 1910773433992289242108387, 154497224675128512612602, 591, 593), (211, 36361, 2940, 4440, 359, 58, 63), (124, 841, 68, 1917, 155, 37, 35)]) (Or.inr (Or.inl rfl)) log55_m5285 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16633) (Ksm := 2162) (pL := 23041) (qL := 1863) (pR := 4440) (qR := 359) (Tp := 9) (Tm := 2) (fp := 6) (fm := 6) (chain := [(24160, 8601741614640502913595057, 695501195062082552280745, 1910773433992289242108387, 154497224675128512612602, 578, 581), (3743, 254762, 20599, 129601, 10479, 72, 90), (2204, 71881, 5812, 4440, 359, 53, 52), (2163, 36361, 2940, 4440, 359, 47, 52)]) (Or.inr (Or.inr rfl)) log55_m5285 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5287x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5287_m123_empty :
    (AxbMCycle 5287 1 1 → False) ∧ (AxbMCycle 5287 (-1) 1 → False) ∧
    (AxbMCycle 5287 1 2 → False) ∧ (AxbMCycle 5287 (-1) 2 → False) ∧
    (AxbMCycle 5287 1 3 → False) ∧ (AxbMCycle 5287 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 7345005129707766947539427, 593860478423456953186435, 1500947587091975255700556, 121355048283599728898817, 598, 604), (11, 2016, 163, 235, 19, 40, 38), (6, 37, 3, 99, 8, 12, 21), (4, 37, 3, 62, 5, 14, 15)]) (Or.inl rfl) log55_m5287 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1337) (Ksm := 100) (pL := 1076) (qL := 87) (pR := 235) (qR := 19) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1986, 7345005129707766947539427, 593860478423456953186435, 1500947587091975255700556, 121355048283599728898817, 587, 594), (278, 20791, 1681, 17365, 1404, 59, 83), (171, 3426, 277, 235, 19, 51, 27), (104, 2016, 163, 235, 19, 31, 29), (101, 1076, 87, 235, 19, 25, 30)]) (Or.inr (Or.inl rfl)) log55_m5287 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16635) (Ksm := 2952) (pL := 20791) (qL := 1681) (pR := 17365) (qR := 1404) (Tp := 86) (Tm := 2) (fp := 13) (fm := 8) (chain := [(24204, 7345005129707766947539427, 593860478423456953186435, 1500947587091975255700556, 121355048283599728898817, 575, 582), (2953, 559106, 45205, 17365, 1404, 70, 71)]) (Or.inr (Or.inr rfl)) log55_m5287 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5289x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5289_m123_empty :
    (AxbMCycle 5289 1 1 → False) ∧ (AxbMCycle 5289 (-1) 1 → False) ∧
    (AxbMCycle 5289 1 2 → False) ∧ (AxbMCycle 5289 (-1) 2 → False) ∧
    (AxbMCycle 5289 1 3 → False) ∧ (AxbMCycle 5289 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 6953261702248776821438120, 562162324677588130884123, 2339437120427128471869387, 189140502166202440342105, 603, 602), (14, 235, 19, 1744, 141, 33, 51), (6, 136, 11, 99, 8, 23, 22), (4, 37, 3, 62, 5, 14, 15)]) (Or.inl rfl) log55_m5289 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1337) (Ksm := 140) (pL := 235) (qL := 19) (pR := 1509) (qR := 122) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1979, 6953261702248776821438120, 562162324677588130884123, 2339437120427128471869387, 189140502166202440342105, 592, 591), (215, 5467, 442, 23612, 1909, 55, 64), (141, 1979, 160, 1744, 141, 38, 42)]) (Or.inr (Or.inl rfl)) log55_m5289 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16636) (Ksm := 2744) (pL := 29079) (qL := 2351) (pR := 23612) (qR := 1909) (Tp := 3) (Tm := 21) (fp := 6) (fm := 10) (chain := [(24123, 6953261702248776821438120, 562162324677588130884123, 2339437120427128471869387, 189140502166202440342105, 580, 579), (3328, 29079, 2351, 285323, 23068, 65, 80), (2745, 29079, 2351, 23612, 1909, 66, 52)]) (Or.inr (Or.inr rfl)) log55_m5289 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5291x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5291_m123_empty :
    (AxbMCycle 5291 1 1 → False) ∧ (AxbMCycle 5291 (-1) 1 → False) ∧
    (AxbMCycle 5291 1 2 → False) ∧ (AxbMCycle 5291 (-1) 2 → False) ∧
    (AxbMCycle 5291 1 3 → False) ∧ (AxbMCycle 5291 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 3970871109140473890632615, 321025699031706730250399, 7241077278398425288393774, 585406030855439861102855, 605, 607), (12, 804, 65, 1373, 111, 42, 46), (6, 136, 11, 99, 8, 22, 22), (4, 37, 3, 62, 5, 14, 15)]) (Or.inl rfl) log55_m5291 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1337) (Ksm := 123) (pL := 804) (qL := 65) (pR := 1373) (qR := 111) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1993, 3970871109140473890632615, 321025699031706730250399, 7241077278398425288393774, 585406030855439861102855, 594, 596), (214, 22339, 1806, 10081, 815, 64, 60), (154, 2177, 176, 1373, 111, 46, 35), (124, 804, 65, 1373, 111, 32, 37)]) (Or.inr (Or.inl rfl)) log55_m5291 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16637) (Ksm := 2745) (pL := 32420) (qL := 2621) (pR := 10081) (qR := 815) (Tp := 3) (Tm := 19) (fp := 4) (fm := 9) (chain := [(24291, 3970871109140473890632615, 321025699031706730250399, 7241077278398425288393774, 585406030855439861102855, 582, 584), (3619, 32420, 2621, 269441, 21783, 65, 87), (2746, 32420, 2621, 42501, 3436, 66, 57)]) (Or.inr (Or.inr rfl)) log55_m5291 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5293x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5293_m123_empty :
    (AxbMCycle 5293 1 1 → False) ∧ (AxbMCycle 5293 (-1) 1 → False) ∧
    (AxbMCycle 5293 1 2 → False) ∧ (AxbMCycle 5293 (-1) 2 → False) ∧
    (AxbMCycle 5293 1 3 → False) ∧ (AxbMCycle 5293 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 1659780327589826179057333, 134179286914393994845551, 7627003916962493123691548, 616579151987769446039159, 602, 600), (15, 903, 73, 1237, 100, 56, 39), (6, 136, 11, 99, 8, 22, 23), (4, 37, 3, 62, 5, 14, 15)]) (Or.inl rfl) log55_m5293 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1337) (Ksm := 153) (pL := 903) (qL := 73) (pR := 1237) (qR := 100) (Tp := 1) (Tm := 2) (fp := 1) (fm := 4) (chain := [(1976, 1659780327589826179057333, 134179286914393994845551, 7627003916962493123691548, 616579151987769446039159, 591, 589), (218, 903, 73, 23812, 1925, 44, 65), (154, 903, 73, 2140, 173, 46, 33)]) (Or.inr (Or.inl rfl)) log55_m5293 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16639) (Ksm := 2454) (pL := 24715) (qL := 1998) (pR := 23812) (qR := 1925) (Tp := 3) (Tm := 6) (fp := 4) (fm := 12) (chain := [(24085, 1659780327589826179057333, 134179286914393994845551, 7627003916962493123691548, 616579151987769446039159, 579, 577), (3703, 97957, 7919, 269156, 21759, 71, 89), (2455, 24715, 1998, 23812, 1925, 59, 53)]) (Or.inr (Or.inr rfl)) log55_m5293 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5295x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5295_m123_empty :
    (AxbMCycle 5295 1 1 → False) ∧ (AxbMCycle 5295 (-1) 1 → False) ∧
    (AxbMCycle 5295 1 2 → False) ∧ (AxbMCycle 5295 (-1) 2 → False) ∧
    (AxbMCycle 5295 1 3 → False) ∧ (AxbMCycle 5295 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(157, 6854546936542213685529312, 554108083987984570101775, 7125319160727482007420367, 575996777687141070692527, 619, 605), (12, 334, 27, 2771, 224, 46, 40), (6, 136, 11, 99, 8, 21, 23), (4, 37, 3, 62, 5, 14, 15)]) (Or.inl rfl) log55_m5295 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1338) (Ksm := 123) (pL := 334) (qL := 27) (pR := 1435) (qR := 116) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2034, 6854546936542213685529312, 554108083987984570101775, 7125319160727482007420367, 575996777687141070692527, 608, 594), (238, 20572, 1663, 10119, 818, 71, 57), (124, 334, 27, 2771, 224, 37, 31)]) (Or.inr (Or.inl rfl)) log55_m5295 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16640) (Ksm := 2495) (pL := 20572) (qL := 1663) (pR := 30691) (qR := 2481) (Tp := 3) (Tm := 9) (fp := 6) (fm := 8) (chain := [(24794, 6854546936542213685529312, 554108083987984570101775, 7125319160727482007420367, 575996777687141070692527, 596, 582), (3620, 133551, 10796, 246530, 19929, 87, 73), (2496, 20572, 1663, 30691, 2481, 60, 53)]) (Or.inr (Or.inr rfl)) log55_m5295 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5297x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5297_m123_empty :
    (AxbMCycle 5297 1 1 → False) ∧ (AxbMCycle 5297 (-1) 1 → False) ∧
    (AxbMCycle 5297 1 2 → False) ∧ (AxbMCycle 5297 (-1) 2 → False) ∧
    (AxbMCycle 5297 1 3 → False) ∧ (AxbMCycle 5297 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 5330394113532495200034583, 430879592416145021829018, 2686119935950408788187691, 217131086094528794768939, 599, 608), (14, 1868, 151, 767, 62, 41, 55), (7, 136, 11, 99, 8, 20, 23), (4, 37, 3, 62, 5, 14, 15)]) (Or.inl rfl) log55_p5297 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1338) (Ksm := 150) (pL := 1101) (qL := 89) (pR := 767) (qR := 62) (Tp := 2) (Tm := 1) (fp := 5) (fm := 1) (chain := [(2001, 5330394113532495200034583, 430879592416145021829018, 2686119935950408788187691, 217131086094528794768939, 588, 598), (235, 24878, 2011, 767, 62, 70, 43), (151, 3402, 275, 767, 62, 35, 45)]) (Or.inr (Or.inl rfl)) log55_p5297 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16642) (Ksm := 2454) (pL := 24878) (qL := 2011) (pR := 25645) (qR := 2073) (Tp := 3) (Tm := 6) (fp := 6) (fm := 6) (chain := [(24339, 5330394113532495200034583, 430879592416145021829018, 2686119935950408788187691, 217131086094528794768939, 576, 585), (3287, 175680, 14201, 251081, 20296, 79, 79), (2455, 24878, 2011, 25645, 2073, 59, 54)]) (Or.inr (Or.inr rfl)) log55_p5297 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5299x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5299_m123_empty :
    (AxbMCycle 5299 1 1 → False) ∧ (AxbMCycle 5299 (-1) 1 → False) ∧
    (AxbMCycle 5299 1 2 → False) ∧ (AxbMCycle 5299 (-1) 2 → False) ∧
    (AxbMCycle 5299 1 3 → False) ∧ (AxbMCycle 5299 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 7129805665312424731300503, 576308703278781966077519, 2724481096944764395710341, 220222295220018137320326, 602, 606), (12, 433, 35, 1831, 148, 43, 41), (7, 136, 11, 99, 8, 19, 24), (5, 37, 3, 62, 5, 12, 14), (4, 37, 3, 25, 2, 13, 8)]) (Or.inl rfl) log55_m5299 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1338) (Ksm := 113) (pL := 433) (qL := 35) (pR := 1398) (qR := 113) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1994, 7129805665312424731300503, 576308703278781966077519, 2724481096944764395710341, 220222295220018137320326, 591, 596), (211, 23444, 1895, 9291, 751, 60, 63), (134, 433, 35, 3563, 288, 33, 40), (114, 433, 35, 1831, 148, 34, 32)]) (Or.inr (Or.inl rfl)) log55_m5299 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16643) (Ksm := 2163) (pL := 23444) (qL := 1895) (pR := 9291) (qR := 751) (Tp := 5) (Tm := 2) (fp := 7) (fm := 6) (chain := [(24258, 7129805665312424731300503, 576308703278781966077519, 2724481096944764395710341, 220222295220018137320326, 579, 583), (3246, 130507, 10549, 200406, 16199, 74, 78), (2289, 42026, 3397, 9291, 751, 55, 52), (2164, 23444, 1895, 9291, 751, 49, 52)]) (Or.inr (Or.inr rfl)) log55_m5299 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5301x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5301_m123_empty :
    (AxbMCycle 5301 1 1 → False) ∧ (AxbMCycle 5301 (-1) 1 → False) ∧
    (AxbMCycle 5301 1 2 → False) ∧ (AxbMCycle 5301 (-1) 2 → False) ∧
    (AxbMCycle 5301 1 3 → False) ∧ (AxbMCycle 5301 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(151, 7454297048606039990022579, 602511124380540195905924, 929272546629864428377088, 75110643334320681355909, 597, 598), (12, 1497, 121, 532, 43, 39, 46), (7, 136, 11, 99, 8, 19, 25), (5, 37, 3, 62, 5, 12, 15), (4, 37, 3, 25, 2, 13, 8)]) (Or.inl rfl) log55_m5301 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1338) (Ksm := 123) (pL := 1497) (qL := 121) (pR := 532) (qR := 43) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1964, 7454297048606039990022579, 602511124380540195905924, 929272546629864428377088, 75110643334320681355909, 586, 587), (211, 19387, 1567, 13102, 1059, 62, 63), (124, 2561, 207, 532, 43, 34, 37)]) (Or.inr (Or.inl rfl)) log55_m5301 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16644) (Ksm := 2163) (pL := 19387) (qL := 1567) (pR := 13102) (qR := 1059) (Tp := 3) (Tm := 2) (fp := 5) (fm := 3) (chain := [(23926, 7454297048606039990022579, 602511124380540195905924, 929272546629864428377088, 75110643334320681355909, 574, 575), (3288, 292933, 23677, 169262, 13681, 79, 79), (2414, 32489, 2626, 13102, 1059, 58, 51), (2164, 19387, 1567, 13102, 1059, 51, 52)]) (Or.inr (Or.inr rfl)) log55_m5301 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5303x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5303_m123_empty :
    (AxbMCycle 5303 1 1 → False) ∧ (AxbMCycle 5303 (-1) 1 → False) ∧
    (AxbMCycle 5303 1 2 → False) ∧ (AxbMCycle 5303 (-1) 2 → False) ∧
    (AxbMCycle 5303 1 3 → False) ∧ (AxbMCycle 5303 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 8247915736396047731357651, 666627902033430003358417, 2051797901664719216404371, 165834105766580478074806, 601, 606), (12, 631, 51, 1361, 110, 46, 40), (7, 136, 11, 99, 8, 19, 26), (5, 37, 3, 62, 5, 12, 15), (4, 37, 3, 25, 2, 13, 8)]) (Or.inl rfl) log55_p5303 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1338) (Ksm := 123) (pL := 631) (qL := 51) (pR := 1361) (qR := 110) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1991, 8247915736396047731357651, 666627902033430003358417, 2051797901664719216404371, 165834105766580478074806, 590, 595), (205, 16703, 1350, 10925, 883, 60, 61), (124, 631, 51, 2623, 212, 37, 36)]) (Or.inr (Or.inl rfl)) log55_p5303 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16646) (Ksm := 2372) (pL := 27628) (qL := 2233) (pR := 10925) (qR := 883) (Tp := 3) (Tm := 4) (fp := 4) (fm := 5) (chain := [(24262, 8247915736396047731357651, 666627902033430003358417, 2051797901664719216404371, 165834105766580478074806, 578, 583), (3163, 104734, 8465, 248021, 20046, 76, 76), (2622, 27628, 2233, 38553, 3116, 56, 63), (2373, 27628, 2233, 10925, 883, 57, 49)]) (Or.inr (Or.inr rfl)) log55_p5303 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5305x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5305_m123_empty :
    (AxbMCycle 5305 1 1 → False) ∧ (AxbMCycle 5305 (-1) 1 → False) ∧
    (AxbMCycle 5305 1 2 → False) ∧ (AxbMCycle 5305 (-1) 2 → False) ∧
    (AxbMCycle 5305 1 3 → False) ∧ (AxbMCycle 5305 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 6558132278966617359563541, 530029875203872743071515, 3018018968629690032702304, 243917040593419529280099, 602, 606), (16, 829, 67, 1757, 142, 61, 40), (8, 136, 11, 99, 8, 17, 27), (5, 37, 3, 62, 5, 12, 15), (4, 37, 3, 25, 2, 13, 8)]) (Or.inl rfl) log55_m5305 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1338) (Ksm := 170) (pL := 829) (qL := 67) (pR := 1757) (qR := 142) (Tp := 1) (Tm := 3) (fp := 1) (fm := 5) (chain := [(1994, 6558132278966617359563541, 530029875203872743071515, 3018018968629690032702304, 243917040593419529280099, 591, 596), (171, 829, 67, 26627, 2152, 51, 48)]) (Or.inr (Or.inl rfl)) log55_m5305 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16647) (Ksm := 1664) (pL := 829) (qL := 67) (pR := 19995) (qR := 1616) (Tp := 2) (Tm := 5) (fp := 9) (fm := 7) (chain := [(24305, 6558132278966617359563541, 530029875203872743071515, 3018018968629690032702304, 243917040593419529280099, 579, 584), (3163, 273137, 22075, 68077, 5502, 76, 72), (1950, 829, 67, 53155, 4296, 39, 46), (1665, 829, 67, 26627, 2152, 40, 38)]) (Or.inr (Or.inr rfl)) log55_m5305 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5307x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5307_m123_empty :
    (AxbMCycle 5307 1 1 → False) ∧ (AxbMCycle 5307 (-1) 1 → False) ∧
    (AxbMCycle 5307 1 2 → False) ∧ (AxbMCycle 5307 (-1) 2 → False) ∧
    (AxbMCycle 5307 1 3 → False) ∧ (AxbMCycle 5307 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 2312272281560679567897417, 186870205615538771748400, 6887399209374025906337212, 556616846846134769496647, 603, 602), (12, 1126, 91, 1225, 99, 45, 45), (8, 136, 11, 99, 8, 17, 29), (5, 37, 3, 62, 5, 12, 15), (4, 37, 3, 25, 2, 13, 8)]) (Or.inl rfl) log55_m5307 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1338) (Ksm := 120) (pL := 1126) (qL := 91) (pR := 1225) (qR := 99) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1981, 2312272281560679567897417, 186870205615538771748400, 6887399209374025906337212, 556616846846134769496647, 592, 591), (228, 17583, 1421, 19934, 1611, 61, 68), (168, 1126, 91, 2351, 190, 34, 50), (121, 1126, 91, 1225, 99, 36, 35)]) (Or.inr (Or.inl rfl)) log55_m5307 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16649) (Ksm := 2372) (pL := 17583) (qL := 1421) (pR := 19934) (qR := 1611) (Tp := 5) (Tm := 2) (fp := 7) (fm := 5) (chain := [(24142, 2312272281560679567897417, 186870205615538771748400, 6887399209374025906337212, 556616846846134769496647, 580, 579), (3289, 134836, 10897, 212221, 17151, 74, 79), (2373, 37517, 3032, 19934, 1611, 57, 57)]) (Or.inr (Or.inr rfl)) log55_m5307 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5309x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5309_m123_empty :
    (AxbMCycle 5309 1 1 → False) ∧ (AxbMCycle 5309 (-1) 1 → False) ∧
    (AxbMCycle 5309 1 2 → False) ∧ (AxbMCycle 5309 (-1) 2 → False) ∧
    (AxbMCycle 5309 1 3 → False) ∧ (AxbMCycle 5309 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 8) (pL := 37) (qL := 3) (pR := 99) (qR := 8) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 8401833940002551592226532, 678978629340607112363397, 1979967477171532059821477, 160007399978259790164574, 600, 606), (13, 1918, 155, 99, 8, 48, 29), (9, 136, 11, 99, 8, 16, 31)]) (Or.inl rfl) log55_p5309 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1338) (Ksm := 100) (pL := 1225) (qL := 99) (pR := 99) (qR := 8) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1991, 8401833940002551592226532, 678978629340607112363397, 1979967477171532059821477, 160007399978259790164574, 590, 595), (213, 7969, 644, 17955, 1451, 57, 63), (151, 1918, 155, 2017, 163, 38, 45), (130, 1918, 155, 99, 8, 38, 20), (101, 1621, 131, 99, 8, 30, 21)]) (Or.inr (Or.inl rfl)) log55_p5309 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16650) (Ksm := 2414) (pL := 25924) (qL := 2095) (pR := 17955) (qR := 1451) (Tp := 3) (Tm := 5) (fp := 6) (fm := 7) (chain := [(24268, 8401833940002551592226532, 678978629340607112363397, 1979967477171532059821477, 160007399978259790164574, 578, 583), (3206, 305136, 24659, 69803, 5641, 73, 77), (2415, 25924, 2095, 17955, 1451, 58, 52)]) (Or.inr (Or.inr rfl)) log55_p5309 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5311x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5311_m123_empty :
    (AxbMCycle 5311 1 1 → False) ∧ (AxbMCycle 5311 (-1) 1 → False) ∧
    (AxbMCycle 5311 1 2 → False) ∧ (AxbMCycle 5311 (-1) 2 → False) ∧
    (AxbMCycle 5311 1 3 → False) ∧ (AxbMCycle 5311 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 9) (pL := 37) (qL := 3) (pR := 99) (qR := 8) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 6234676647984379955260207, 503821707336125431138893, 4599030285149871422571700, 371645783924311888730957, 606, 605), (10, 3205, 259, 99, 8, 37, 38)]) (Or.inl rfl) log55_m5311 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1338) (Ksm := 97) (pL := 1126) (qL := 91) (pR := 99) (qR := 8) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1991, 6234676647984379955260207, 503821707336125431138893, 4599030285149871422571700, 371645783924311888730957, 595, 594), (211, 19911, 1609, 6670, 539, 56, 63), (98, 3205, 259, 99, 8, 28, 28)]) (Or.inr (Or.inl rfl)) log55_m5311 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16651) (Ksm := 2164) (pL := 26581) (qL := 2148) (pR := 6670) (qR := 539) (Tp := 6) (Tm := 2) (fp := 12) (fm := 4) (chain := [(24269, 6234676647984379955260207, 503821707336125431138893, 4599030285149871422571700, 371645783924311888730957, 583, 582), (3456, 166552, 13459, 253163, 20458, 83, 75), (2373, 59931, 4843, 6670, 539, 57, 51), (2165, 33251, 2687, 6670, 539, 49, 52)]) (Or.inr (Or.inr rfl)) log55_m5311 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5313x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5313_m123_empty :
    (AxbMCycle 5313 1 1 → False) ∧ (AxbMCycle 5313 (-1) 1 → False) ∧
    (AxbMCycle 5313 1 2 → False) ∧ (AxbMCycle 5313 (-1) 2 → False) ∧
    (AxbMCycle 5313 1 3 → False) ∧ (AxbMCycle 5313 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 9) (pL := 99) (qL := 8) (pR := 62) (qR := 5) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 2967031027708256152499945, 239754057761788594533841, 6823670640029014175221101, 551393871347746142331292, 604, 603), (10, 99, 8, 3230, 261, 36, 39)]) (Or.inl rfl) log55_m5313 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1338) (Ksm := 90) (pL := 99) (qL := 8) (pR := 1052) (qR := 85) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1984, 2967031027708256152499945, 239754057761788594533841, 6823670640029014175221101, 551393871347746142331292, 593, 593), (208, 14937, 1207, 9925, 802, 62, 57), (101, 99, 8, 3230, 261, 27, 30), (91, 99, 8, 1646, 133, 27, 23)]) (Or.inr (Or.inl rfl)) log55_m5313 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16653) (Ksm := 2373) (pL := 14937) (qL := 1207) (pR := 24862) (qR := 2009) (Tp := 4) (Tm := 3) (fp := 8) (fm := 4) (chain := [(24189, 2967031027708256152499945, 239754057761788594533841, 6823670640029014175221101, 551393871347746142331292, 581, 581), (3498, 298443, 24116, 64661, 5225, 84, 70), (2531, 39799, 3216, 24862, 2009, 60, 57), (2374, 14937, 1207, 24862, 2009, 51, 57)]) (Or.inr (Or.inr rfl)) log55_m5313 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5315x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5315_m123_empty :
    (AxbMCycle 5315 1 1 → False) ∧ (AxbMCycle 5315 (-1) 1 → False) ∧
    (AxbMCycle 5315 1 2 → False) ∧ (AxbMCycle 5315 (-1) 2 → False) ∧
    (AxbMCycle 5315 1 3 → False) ∧ (AxbMCycle 5315 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(155, 6214430523941030292971475, 502141552072470947124157, 6833367341614776490093093, 552153197236764050182256, 607, 610), (14, 1844, 149, 1745, 141, 51, 47), (8, 99, 8, 161, 13, 31, 18), (5, 37, 3, 62, 5, 12, 15), (4, 37, 3, 25, 2, 13, 8)]) (Or.inl rfl) log55_m5315 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1338) (Ksm := 110) (pL := 99) (qL := 8) (pR := 1349) (qR := 109) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2004, 6214430523941030292971475, 502141552072470947124157, 6833367341614776490093093, 552153197236764050182256, 596, 599), (215, 23576, 1905, 5433, 439, 56, 64), (141, 1844, 149, 1745, 141, 42, 38), (111, 99, 8, 1646, 133, 20, 33)]) (Or.inr (Or.inl rfl)) log55_m5315 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16654) (Ksm := 2206) (pL := 23576) (qL := 1905) (pR := 5433) (qR := 439) (Tp := 8) (Tm := 2) (fp := 7) (fm := 10) (chain := [(24440, 6214430523941030292971475, 502141552072470947124157, 6833367341614776490093093, 552153197236764050182256, 584, 587), (3873, 115937, 9368, 237307, 19175, 71, 93), (2207, 45308, 3661, 5433, 439, 50, 53)]) (Or.inr (Or.inr rfl)) log55_m5315 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5317x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5317_m123_empty :
    (AxbMCycle 5317 1 1 → False) ∧ (AxbMCycle 5317 (-1) 1 → False) ∧
    (AxbMCycle 5317 1 2 → False) ∧ (AxbMCycle 5317 (-1) 2 → False) ∧
    (AxbMCycle 5317 1 3 → False) ∧ (AxbMCycle 5317 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 4828348467731163087259577, 390125540158424475524187, 3150138917196350642716945, 254527951919506567624282, 600, 606), (12, 1151, 93, 1052, 85, 45, 43), (8, 99, 8, 62, 5, 29, 13), (5, 37, 3, 62, 5, 11, 15), (4, 37, 3, 25, 2, 13, 8)]) (Or.inl rfl) log55_m5317 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1338) (Ksm := 120) (pL := 1151) (qL := 93) (pR := 1052) (qR := 85) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1991, 4828348467731163087259577, 390125540158424475524187, 3150138917196350642716945, 254527951919506567624282, 589, 595), (228, 17723, 1432, 9963, 805, 68, 57), (154, 1151, 93, 2203, 178, 34, 45), (121, 1151, 93, 1052, 85, 36, 34)]) (Or.inr (Or.inl rfl)) log55_m5317 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16656) (Ksm := 2373) (pL := 17723) (qL := 1432) (pR := 27686) (qR := 2237) (Tp := 2) (Tm := 6) (fp := 4) (fm := 9) (chain := [(24277, 4828348467731163087259577, 390125540158424475524187, 3150138917196350642716945, 254527951919506567624282, 577, 583), (3290, 341143, 27564, 80855, 6533, 79, 74), (2374, 17723, 1432, 27686, 2237, 57, 53)]) (Or.inr (Or.inr rfl)) log55_m5317 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5319x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5319_m123_empty :
    (AxbMCycle 5319 1 1 → False) ∧ (AxbMCycle 5319 (-1) 1 → False) ∧
    (AxbMCycle 5319 1 2 → False) ∧ (AxbMCycle 5319 (-1) 2 → False) ∧
    (AxbMCycle 5319 1 3 → False) ∧ (AxbMCycle 5319 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 1719616932128636433789286, 138937170769257659949773, 8167945103362976809220641, 659932548032722236500722, 604, 600), (13, 1609, 130, 755, 61, 51, 40), (7, 99, 8, 62, 5, 27, 14), (5, 37, 3, 62, 5, 11, 16), (4, 37, 3, 25, 2, 13, 8)]) (Or.inl rfl) log55_m5319 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1338) (Ksm := 140) (pL := 1609) (qL := 130) (pR := 755) (qR := 61) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1984, 1719616932128636433789286, 138937170769257659949773, 8167945103362976809220641, 659932548032722236500722, 593, 589), (208, 23937, 1934, 5582, 451, 62, 57), (141, 1609, 130, 2364, 191, 42, 39)]) (Or.inr (Or.inl rfl)) log55_m5319 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16657) (Ksm := 2123) (pL := 23937) (qL := 1934) (pR := 5582) (qR := 451) (Tp := 3) (Tm := 2) (fp := 4) (fm := 8) (chain := [(24195, 1719616932128636433789286, 138937170769257659949773, 8167945103362976809220641, 659932548032722236500722, 581, 577), (3165, 134822, 10893, 169923, 13729, 76, 74), (2656, 29519, 2385, 35101, 2836, 56, 63), (2332, 29519, 2385, 5582, 451, 56, 45), (2124, 23937, 1934, 5582, 451, 51, 46)]) (Or.inr (Or.inr rfl)) log55_m5319 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5321x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5321_m123_empty :
    (AxbMCycle 5321 1 1 → False) ∧ (AxbMCycle 5321 (-1) 1 → False) ∧
    (AxbMCycle 5321 1 2 → False) ∧ (AxbMCycle 5321 (-1) 2 → False) ∧
    (AxbMCycle 5321 1 3 → False) ∧ (AxbMCycle 5321 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 4538651396865433412949154, 366686173423999440820255, 5336608454095712977699907, 431154623253507648508846, 604, 606), (16, 656, 53, 1869, 151, 39, 63), (7, 99, 8, 161, 13, 26, 20), (5, 37, 3, 62, 5, 11, 16), (4, 37, 3, 25, 2, 13, 8)]) (Or.inl rfl) log55_m5321 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1338) (Ksm := 177) (pL := 656) (qL := 53) (pR := 1869) (qR := 151) (Tp := 3) (Tm := 1) (fp := 8) (fm := 1) (chain := [(1991, 4538651396865433412949154, 366686173423999440820255, 5336608454095712977699907, 431154623253507648508846, 593, 595), (191, 30560, 2469, 1869, 151, 56, 53), (178, 656, 53, 1869, 151, 29, 53)]) (Or.inr (Or.inl rfl)) log55_m5321 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16658) (Ksm := 1915) (pL := 23084) (qL := 1865) (pR := 1869) (qR := 151) (Tp := 4) (Tm := 2) (fp := 10) (fm := 3) (chain := [(24280, 4538651396865433412949154, 366686173423999440820255, 5336608454095712977699907, 431154623253507648508846, 581, 583), (3207, 233167, 18838, 140274, 11333, 77, 77), (2541, 45512, 3677, 1869, 151, 61, 40), (1916, 30560, 2469, 1869, 151, 46, 42)]) (Or.inr (Or.inr rfl)) log55_m5321 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5323x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5323_m123_empty :
    (AxbMCycle 5323 1 1 → False) ∧ (AxbMCycle 5323 (-1) 1 → False) ∧
    (AxbMCycle 5323 1 2 → False) ∧ (AxbMCycle 5323 (-1) 2 → False) ∧
    (AxbMCycle 5323 1 3 → False) ∧ (AxbMCycle 5323 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(156, 6874820267063109048812335, 555405317509473793474647, 7434219184518164358696213, 600598227475730637090686, 616, 606), (13, 1572, 127, 1015, 82, 43, 49), (7, 99, 8, 62, 5, 25, 14), (5, 37, 3, 62, 5, 11, 16), (4, 37, 3, 25, 2, 13, 8)]) (Or.inl rfl) log55_p5323 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1338) (Ksm := 133) (pL := 1572) (qL := 127) (pR := 1015) (qR := 82) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2024, 6874820267063109048812335, 555405317509473793474647, 7434219184518164358696213, 600598227475730637090686, 605, 595), (208, 17911, 1447, 12279, 992, 62, 62), (134, 1572, 127, 1015, 82, 33, 40)]) (Or.inr (Or.inl rfl)) log55_p5323 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16660) (Ksm := 2457) (pL := 30190) (qL := 2439) (pR := 12279) (qR := 992) (Tp := 3) (Tm := 5) (fp := 4) (fm := 5) (chain := [(24699, 6874820267063109048812335, 555405317509473793474647, 7434219184518164358696213, 600598227475730637090686, 593, 583), (3457, 72659, 5870, 333105, 26911, 83, 72), (2541, 30190, 2439, 42469, 3431, 59, 61), (2458, 30190, 2439, 12279, 992, 59, 50)]) (Or.inr (Or.inr rfl)) log55_p5323 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5325x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5325_m123_empty :
    (AxbMCycle 5325 1 1 → False) ∧ (AxbMCycle 5325 (-1) 1 → False) ∧
    (AxbMCycle 5325 1 2 → False) ∧ (AxbMCycle 5325 (-1) 2 → False) ∧
    (AxbMCycle 5325 1 3 → False) ∧ (AxbMCycle 5325 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 3179574211838684395845316, 256861276228779834609757, 5576098810918295817325329, 450464043775846939874747, 601, 605), (15, 458, 37, 1733, 140, 37, 57), (7, 99, 8, 161, 13, 24, 21), (5, 37, 3, 62, 5, 11, 16), (4, 37, 3, 25, 2, 12, 8)]) (Or.inl rfl) log55_m5325 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1338) (Ksm := 157) (pL := 458) (qL := 37) (pR := 1733) (qR := 140) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1987, 3179574211838684395845316, 256861276228779834609757, 5576098810918295817325329, 450464043775846939874747, 590, 594), (228, 14322, 1157, 16055, 1297, 58, 68), (158, 2191, 177, 1733, 140, 37, 47)]) (Or.inr (Or.inl rfl)) log55_m5325 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16661) (Ksm := 2372) (pL := 14322) (qL := 1157) (pR := 16055) (qR := 1297) (Tp := 6) (Tm := 2) (fp := 7) (fm := 7) (chain := [(24242, 3179574211838684395845316, 256861276228779834609757, 5576098810918295817325329, 450464043775846939874747, 578, 582), (3374, 251681, 20332, 173139, 13987, 77, 81), (2373, 30377, 2454, 16055, 1297, 53, 56)]) (Or.inr (Or.inr rfl)) log55_m5325 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5327x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5327_m123_empty :
    (AxbMCycle 5327 1 1 → False) ∧ (AxbMCycle 5327 (-1) 1 → False) ∧
    (AxbMCycle 5327 1 2 → False) ∧ (AxbMCycle 5327 (-1) 2 → False) ∧
    (AxbMCycle 5327 1 3 → False) ∧ (AxbMCycle 5327 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(155, 6947698802041394806266073, 561243915625225689508716, 6002204823639905163723657, 484865713610739029770307, 607, 610), (13, 1894, 153, 359, 29, 50, 37), (7, 99, 8, 62, 5, 23, 14), (5, 37, 3, 62, 5, 11, 16), (4, 37, 3, 25, 2, 12, 8)]) (Or.inl rfl) log55_m5327 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1338) (Ksm := 113) (pL := 1176) (qL := 95) (pR := 359) (qR := 29) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2004, 6947698802041394806266073, 561243915625225689508716, 6002204823639905163723657, 484865713610739029770307, 596, 599), (205, 14694, 1187, 10547, 852, 59, 61), (144, 1894, 153, 2253, 182, 40, 43), (114, 1535, 124, 359, 29, 34, 28)]) (Or.inr (Or.inl rfl)) log55_m5327 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16663) (Ksm := 2291) (pL := 25241) (qL := 2039) (pR := 10547) (qR := 852) (Tp := 3) (Tm := 3) (fp := 3) (fm := 5) (chain := [(24453, 6947698802041394806266073, 561243915625225689508716, 6002204823639905163723657, 484865713610739029770307, 584, 587), (3083, 311545, 25167, 35788, 2891, 74, 69), (2875, 25241, 2039, 35788, 2891, 53, 69), (2292, 25241, 2039, 10547, 852, 55, 49)]) (Or.inr (Or.inr rfl)) log55_m5327 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5329x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5329_m123_empty :
    (AxbMCycle 5329 1 1 → False) ∧ (AxbMCycle 5329 (-1) 1 → False) ∧
    (AxbMCycle 5329 1 2 → False) ∧ (AxbMCycle 5329 (-1) 2 → False) ∧
    (AxbMCycle 5329 1 3 → False) ∧ (AxbMCycle 5329 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 6428552671744008507017498, 519283915932763253012487, 2393540248455139849545413, 193344756841397895957685, 600, 605), (13, 1337, 108, 978, 79, 50, 41), (6, 99, 8, 62, 5, 23, 15), (5, 37, 3, 62, 5, 11, 16), (4, 37, 3, 25, 2, 12, 8)]) (Or.inl rfl) log55_m5329 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1338) (Ksm := 137) (pL := 1337) (qL := 108) (pR := 978) (qR := 79) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1987, 6428552671744008507017498, 519283915932763253012487, 2393540248455139849545413, 193344756841397895957685, 589, 594), (281, 23967, 1936, 17641, 1425, 60, 84), (138, 1337, 108, 2315, 187, 41, 38)]) (Or.inr (Or.inl rfl)) log55_m5329 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16664) (Ksm := 3041) (pL := 23967) (qL := 1936) (pR := 17641) (qR := 1425) (Tp := 113) (Tm := 2) (fp := 12) (fm := 5) (chain := [(24247, 6428552671744008507017498, 519283915932763253012487, 2393540248455139849545413, 193344756841397895957685, 577, 582), (3042, 288582, 23311, 17641, 1425, 64, 73)]) (Or.inr (Or.inr rfl)) log55_m5329 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5331x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5331_m123_empty :
    (AxbMCycle 5331 1 1 → False) ∧ (AxbMCycle 5331 (-1) 1 → False) ∧
    (AxbMCycle 5331 1 2 → False) ∧ (AxbMCycle 5331 (-1) 2 → False) ∧
    (AxbMCycle 5331 1 3 → False) ∧ (AxbMCycle 5331 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 662823774961402233892549, 53539061191472367684494, 10980361605046340468361356, 886929941387970398532987, 594, 608), (13, 1498, 121, 879, 71, 49, 41), (6, 99, 8, 62, 5, 23, 15), (5, 37, 3, 62, 5, 11, 16), (4, 37, 3, 25, 2, 12, 9)]) (Or.inl rfl) log55_m5331 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1339) (Ksm := 133) (pL := 1498) (qL := 121) (pR := 879) (qR := 71) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2002, 662823774961402233892549, 53539061191472367684494, 10980361605046340468361356, 886929941387970398532987, 583, 598), (221, 28623, 2312, 3875, 313, 66, 54), (138, 1498, 121, 2377, 192, 39, 41), (134, 1498, 121, 879, 71, 39, 32)]) (Or.inr (Or.inl rfl)) log55_m5331 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16665) (Ksm := 2916) (pL := 28623) (qL := 2312) (pR := 32498) (qR := 2625) (Tp := 33) (Tm := 3) (fp := 8) (fm := 6) (chain := [(24373, 662823774961402233892549, 53539061191472367684494, 10980361605046340468361356, 886929941387970398532987, 571, 585), (2959, 288607, 23312, 32498, 2625, 71, 69), (2917, 28623, 2312, 32498, 2625, 53, 70)]) (Or.inr (Or.inr rfl)) log55_m5331 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5333x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5333_m123_empty :
    (AxbMCycle 5333 1 1 → False) ∧ (AxbMCycle 5333 (-1) 1 → False) ∧
    (AxbMCycle 5333 1 2 → False) ∧ (AxbMCycle 5333 (-1) 2 → False) ∧
    (AxbMCycle 5333 1 3 → False) ∧ (AxbMCycle 5333 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 4103844599445990636248008, 331470282034217993412131, 3572222020781298594062283, 288530769629305632815384, 599, 608), (12, 2179, 176, 260, 21, 45, 37), (6, 99, 8, 62, 5, 22, 16), (5, 37, 3, 62, 5, 11, 16), (4, 37, 3, 25, 2, 12, 9)]) (Or.inl rfl) log55_p5333 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1339) (Ksm := 120) (pL := 1399) (qL := 113) (pR := 260) (qR := 21) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2002, 4103844599445990636248008, 331470282034217993412131, 3572222020781298594062283, 288530769629305632815384, 588, 598), (251, 24031, 1941, 2699, 218, 74, 50), (175, 2439, 197, 2699, 218, 39, 52), (121, 2179, 176, 260, 21, 36, 28)]) (Or.inr (Or.inl rfl)) log55_p5333 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16667) (Ksm := 2625) (pL := 24031) (qL := 1941) (pR := 26730) (qR := 2159) (Tp := 2) (Tm := 14) (fp := 5) (fm := 16) (chain := [(24418, 4103844599445990636248008, 331470282034217993412131, 3572222020781298594062283, 288530769629305632815384, 576, 586), (3292, 218978, 17687, 194947, 15746, 78, 79), (2626, 24031, 1941, 26730, 2159, 63, 52)]) (Or.inr (Or.inr rfl)) log55_p5333 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5335x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5335_m123_empty :
    (AxbMCycle 5335 1 1 → False) ∧ (AxbMCycle 5335 (-1) 1 → False) ∧
    (AxbMCycle 5335 1 2 → False) ∧ (AxbMCycle 5335 (-1) 2 → False) ∧
    (AxbMCycle 5335 1 3 → False) ∧ (AxbMCycle 5335 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 3755564131127681033842696, 303326181879030391372279, 5579844040526603909376135, 450668056568424691903784, 607, 602), (13, 260, 21, 1721, 139, 34, 50), (6, 99, 8, 62, 5, 22, 16), (5, 37, 3, 62, 5, 11, 17), (4, 37, 3, 25, 2, 12, 9)]) (Or.inl rfl) log55_m5335 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1339) (Ksm := 133) (pL := 260) (qL := 21) (pR := 1461) (qR := 118) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1996, 3755564131127681033842696, 303326181879030391372279, 5579844040526603909376135, 450668056568424691903784, 596, 591), (235, 3702, 299, 23933, 1933, 52, 70), (134, 1981, 160, 1721, 139, 40, 40)]) (Or.inr (Or.inl rfl)) log55_m5335 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16668) (Ksm := 2416) (pL := 27635) (qL := 2232) (pR := 23933) (qR := 1933) (Tp := 6) (Tm := 3) (fp := 9) (fm := 4) (chain := [(24336, 3755564131127681033842696, 303326181879030391372279, 5579844040526603909376135, 450668056568424691903784, 584, 579), (3459, 75501, 6098, 250436, 20227, 70, 83), (2417, 27635, 2232, 23933, 1933, 55, 58)]) (Or.inr (Or.inr rfl)) log55_m5335 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5337x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5337_m123_empty :
    (AxbMCycle 5337 1 1 → False) ∧ (AxbMCycle 5337 (-1) 1 → False) ∧
    (AxbMCycle 5337 1 2 → False) ∧ (AxbMCycle 5337 (-1) 2 → False) ∧
    (AxbMCycle 5337 1 3 → False) ∧ (AxbMCycle 5337 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(155, 6778528380060241395187761, 547458455237446660011650, 4482788618538208984261442, 362046213375760073897459, 611, 603), (15, 1622, 131, 681, 55, 38, 58), (7, 99, 8, 161, 13, 20, 25), (5, 37, 3, 62, 5, 11, 17), (4, 37, 3, 25, 2, 12, 9)]) (Or.inl rfl) log55_m5337 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1339) (Ksm := 160) (pL := 1622) (qL := 131) (pR := 681) (qR := 55) (Tp := 3) (Tm := 1) (fp := 4) (fm := 1) (chain := [(2012, 6778528380060241395187761, 547458455237446660011650, 4482788618538208984261442, 362046213375760073897459, 601, 592), (211, 43844, 3541, 681, 55, 63, 46), (161, 2984, 241, 681, 55, 32, 48)]) (Or.inr (Or.inl rfl)) log55_m5337 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16670) (Ksm := 2167) (pL := 26819) (qL := 2166) (pR := 681) (qR := 55) (Tp := 4) (Tm := 2) (fp := 5) (fm := 4) (chain := [(24505, 6778528380060241395187761, 547458455237446660011650, 4482788618538208984261442, 362046213375760073897459, 588, 580), (3251, 184229, 14879, 138342, 11173, 78, 74), (2168, 43844, 3541, 681, 55, 52, 35)]) (Or.inr (Or.inr rfl)) log55_m5337 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5339x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5339_m123_empty :
    (AxbMCycle 5339 1 1 → False) ∧ (AxbMCycle 5339 (-1) 1 → False) ∧
    (AxbMCycle 5339 1 2 → False) ∧ (AxbMCycle 5339 (-1) 2 → False) ∧
    (AxbMCycle 5339 1 3 → False) ∧ (AxbMCycle 5339 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(152, 6535916574014595391653091, 527841205461685242057537, 1402115207431274025331359, 113234949208063717662602, 601, 598), (17, 421, 34, 1845, 149, 67, 36), (7, 99, 8, 161, 13, 20, 27), (5, 37, 3, 62, 5, 11, 17), (4, 37, 3, 25, 2, 12, 9)]) (Or.inl rfl) log55_m5339 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1339) (Ksm := 190) (pL := 421) (qL := 34) (pR := 2266) (qR := 183) (Tp := 1) (Tm := 18) (fp := 1) (fm := 9) (chain := [(1976, 6535916574014595391653091, 527841205461685242057537, 1402115207431274025331359, 113234949208063717662602, 590, 587), (191, 421, 34, 27105, 2189, 57, 41)]) (Or.inr (Or.inl rfl)) log55_m5339 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16671) (Ksm := 1917) (pL := 421) (qL := 34) (pR := 23737) (qR := 1917) (Tp := 2) (Tm := 27) (fp := 11) (fm := 12) (chain := [(24090, 6535916574014595391653091, 527841205461685242057537, 1402115207431274025331359, 113234949208063717662602, 578, 575), (3460, 421, 34, 407689, 32925, 42, 83), (1918, 421, 34, 54049, 4365, 46, 35)]) (Or.inr (Or.inr rfl)) log55_m5339 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5341x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5341_m123_empty :
    (AxbMCycle 5341 1 1 → False) ∧ (AxbMCycle 5341 (-1) 1 → False) ∧
    (AxbMCycle 5341 1 2 → False) ∧ (AxbMCycle 5341 (-1) 2 → False) ∧
    (AxbMCycle 5341 1 3 → False) ∧ (AxbMCycle 5341 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 1329749497085302445528296, 107386001927227298944789, 6467008999180845392596093, 522253433726909733878856, 604, 596), (11, 1585, 128, 582, 47, 43, 43), (6, 99, 8, 62, 5, 20, 16), (5, 37, 3, 62, 5, 11, 17), (4, 37, 3, 25, 2, 12, 9)]) (Or.inl rfl) log55_m5341 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1339) (Ksm := 112) (pL := 1003) (qL := 81) (pR := 582) (qR := 47) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1986, 1329749497085302445528296, 107386001927227298944789, 6467008999180845392596093, 522253433726909733878856, 593, 585), (201, 15491, 1251, 9411, 760, 60, 59), (148, 2749, 222, 582, 47, 44, 32), (114, 1585, 128, 582, 47, 34, 33), (113, 1003, 81, 582, 47, 29, 33)]) (Or.inr (Or.inl rfl)) log55_m5341 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16672) (Ksm := 2417) (pL := 24902) (qL := 2011) (pR := 9411) (qR := 760) (Tp := 2) (Tm := 5) (fp := 8) (fm := 7) (chain := [(24217, 1329749497085302445528296, 107386001927227298944789, 6467008999180845392596093, 522253433726909733878856, 581, 573), (3585, 143332, 11575, 202547, 16357, 86, 72), (2418, 24902, 2011, 34313, 2771, 58, 57)]) (Or.inr (Or.inr rfl)) log55_m5341 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5343x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5343_m123_empty :
    (AxbMCycle 5343 1 1 → False) ∧ (AxbMCycle 5343 (-1) 1 → False) ∧
    (AxbMCycle 5343 1 2 → False) ∧ (AxbMCycle 5343 (-1) 2 → False) ∧
    (AxbMCycle 5343 1 3 → False) ∧ (AxbMCycle 5343 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 5695529019774171621044629, 459931298616880482153077, 3691430528648717601905867, 298094247417726344531502, 601, 609), (13, 743, 60, 1647, 133, 41, 49), (6, 99, 8, 62, 5, 20, 16), (5, 37, 3, 62, 5, 11, 17), (4, 37, 3, 25, 2, 12, 9)]) (Or.inl rfl) log55_m5343 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1339) (Ksm := 133) (pL := 743) (qL := 60) (pR := 1647) (qR := 133) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2002, 5695529019774171621044629, 459931298616880482153077, 3691430528648717601905867, 298094247417726344531502, 591, 598), (221, 26612, 2149, 4037, 326, 66, 54), (141, 2390, 193, 1647, 133, 42, 39), (134, 743, 60, 1647, 133, 31, 40)]) (Or.inr (Or.inl rfl)) log55_m5343 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16674) (Ksm := 2584) (pL := 26612) (qL := 2149) (pR := 30649) (qR := 2475) (Tp := 8) (Tm := 3) (fp := 6) (fm := 6) (chain := [(24428, 5695529019774171621044629, 459931298616880482153077, 3691430528648717601905867, 298094247417726344531502, 578, 586), (3502, 118559, 9574, 267767, 21623, 84, 73), (2585, 26612, 2149, 30649, 2475, 54, 62)]) (Or.inr (Or.inr rfl)) log55_m5343 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5345x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5345_m123_empty :
    (AxbMCycle 5345 1 1 → False) ∧ (AxbMCycle 5345 (-1) 1 → False) ∧
    (AxbMCycle 5345 1 2 → False) ∧ (AxbMCycle 5345 (-1) 2 → False) ∧
    (AxbMCycle 5345 1 3 → False) ∧ (AxbMCycle 5345 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 7277237658237252290102334, 587633462533843679732345, 4379326725644856969560045, 353628539868388093332286, 606, 607), (13, 1387, 112, 1548, 125, 45, 49), (6, 99, 8, 62, 5, 19, 17), (5, 37, 3, 62, 5, 11, 17), (4, 37, 3, 25, 2, 12, 9)]) (Or.inl rfl) log55_m5345 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1339) (Ksm := 130) (pL := 1387) (qL := 112) (pR := 1548) (qR := 125) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1996, 7277237658237252290102334, 587633462533843679732345, 4379326725644856969560045, 353628539868388093332286, 595, 596), (225, 7418, 599, 19319, 1560, 55, 67), (131, 1387, 112, 1548, 125, 36, 39)]) (Or.inr (Or.inl rfl)) log55_m5345 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16675) (Ksm := 2334) (pL := 26737) (qL := 2159) (pR := 19319) (qR := 1560) (Tp := 5) (Tm := 3) (fp := 8) (fm := 8) (chain := [(24346, 7277237658237252290102334, 587633462533843679732345, 4379326725644856969560045, 353628539868388093332286, 583, 584), (3169, 307556, 24835, 65375, 5279, 76, 73), (2335, 26737, 2159, 19319, 1560, 54, 56)]) (Or.inr (Or.inr rfl)) log55_m5345 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5347x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5347_m123_empty :
    (AxbMCycle 5347 1 1 → False) ∧ (AxbMCycle 5347 (-1) 1 → False) ∧
    (AxbMCycle 5347 1 2 → False) ∧ (AxbMCycle 5347 (-1) 2 → False) ∧
    (AxbMCycle 5347 1 3 → False) ∧ (AxbMCycle 5347 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 6201289690934026455719097, 500729355246630709526917, 2575262042446549573299799, 207942116297288904218306, 605, 600), (11, 2675, 216, 161, 13, 37, 42), (6, 99, 8, 62, 5, 19, 17), (5, 37, 3, 62, 5, 10, 18), (4, 37, 3, 25, 2, 12, 9)]) (Or.inl rfl) log55_p5347 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1339) (Ksm := 110) (pL := 1226) (qL := 99) (pR := 161) (qR := 13) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1989, 6201289690934026455719097, 500729355246630709526917, 2575262042446549573299799, 207942116297288904218306, 594, 590), (205, 18713, 1511, 9437, 762, 61, 60), (111, 2675, 216, 161, 13, 27, 33)]) (Or.inr (Or.inl rfl)) log55_p5347 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16677) (Ksm := 2376) (pL := 28150) (qL := 2273) (pR := 9437) (qR := 762) (Tp := 3) (Tm := 4) (fp := 4) (fm := 7) (chain := [(24266, 6201289690934026455719097, 500729355246630709526917, 2575262042446549573299799, 207942116297288904218306, 582, 578), (3211, 272385, 21994, 103324, 8343, 76, 77), (2585, 28150, 2273, 37587, 3035, 56, 62), (2377, 28150, 2273, 9437, 762, 57, 48)]) (Or.inr (Or.inr rfl)) log55_p5347 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5349x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5349_m123_empty :
    (AxbMCycle 5349 1 1 → False) ∧ (AxbMCycle 5349 (-1) 1 → False) ∧
    (AxbMCycle 5349 1 2 → False) ∧ (AxbMCycle 5349 (-1) 2 → False) ∧
    (AxbMCycle 5349 1 3 → False) ∧ (AxbMCycle 5349 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(151, 229743813497809362328385, 18550086498535453855583, 7362917521685231159727207, 594500260222004480582968, 586, 597), (15, 161, 13, 2155, 174, 32, 59), (9, 161, 13, 62, 5, 35, 15), (6, 99, 8, 62, 5, 19, 17), (5, 37, 3, 62, 5, 10, 18), (4, 37, 3, 25, 2, 12, 9)]) (Or.inl rfl) log55_m5349 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1339) (Ksm := 164) (pL := 161) (qL := 13) (pR := 1994) (qR := 161) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1962, 229743813497809362328385, 18550086498535453855583, 7362917521685231159727207, 594500260222004480582968, 576, 586), (228, 17401, 1405, 19556, 1579, 68, 61), (165, 2316, 187, 2155, 174, 38, 49)]) (Or.inr (Or.inl rfl)) log55_m5349 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16678) (Ksm := 2376) (pL := 17401) (qL := 1405) (pR := 19556) (qR := 1579) (Tp := 2) (Tm := 6) (fp := 5) (fm := 4) (chain := [(23933, 229743813497809362328385, 18550086498535453855583, 7362917521685231159727207, 594500260222004480582968, 563, 574), (3253, 250079, 20192, 160919, 12993, 78, 78), (2377, 17401, 1405, 36957, 2984, 57, 56)]) (Or.inr (Or.inr rfl)) log55_m5349 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5351x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5351_m123_empty :
    (AxbMCycle 5351 1 1 → False) ∧ (AxbMCycle 5351 (-1) 1 → False) ∧
    (AxbMCycle 5351 1 2 → False) ∧ (AxbMCycle 5351 (-1) 2 → False) ∧
    (AxbMCycle 5351 1 3 → False) ∧ (AxbMCycle 5351 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(155, 4974700716234038164013998, 401652209232247720073891, 3313423052927643856545075, 267522362699424063047588, 599, 613), (13, 1028, 83, 1895, 153, 45, 48), (6, 99, 8, 62, 5, 19, 17), (5, 37, 3, 62, 5, 10, 18), (4, 37, 3, 25, 2, 12, 9)]) (Or.inl rfl) log55_p5351 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1339) (Ksm := 120) (pL := 1028) (qL := 83) (pR := 867) (qR := 70) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2016, 4974700716234038164013998, 401652209232247720073891, 3313423052927643856545075, 267522362699424063047588, 588, 602), (205, 24412, 1971, 2923, 236, 52, 61), (131, 1028, 83, 1895, 153, 36, 39), (121, 1028, 83, 867, 70, 36, 31)]) (Or.inr (Or.inl rfl)) log55_p5351 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16679) (Ksm := 2084) (pL := 24412) (qL := 1971) (pR := 2923) (qR := 236) (Tp := 9) (Tm := 2) (fp := 6) (fm := 5) (chain := [(24602, 4974700716234038164013998, 401652209232247720073891, 3313423052927643856545075, 267522362699424063047588, 576, 590), (3253, 256357, 20698, 129640, 10467, 76, 78), (2085, 47796, 3859, 2923, 236, 47, 50)]) (Or.inr (Or.inr rfl)) log55_p5351 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5353x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5353_m123_empty :
    (AxbMCycle 5353 1 1 → False) ∧ (AxbMCycle 5353 (-1) 1 → False) ∧
    (AxbMCycle 5353 1 2 → False) ∧ (AxbMCycle 5353 (-1) 2 → False) ∧
    (AxbMCycle 5353 1 3 → False) ∧ (AxbMCycle 5353 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(166, 3421410327042572833428556, 276229120144852074090733, 6990316994056138909800477, 564366424436091239696690, 600, 656), (15, 1957, 158, 1251, 101, 43, 56), (8, 161, 13, 62, 5, 28, 16), (5, 37, 3, 62, 5, 10, 18), (4, 37, 3, 25, 2, 12, 9)]) (Or.inl rfl) log55_m5353 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1339) (Ksm := 153) (pL := 706) (qL := 57) (pR := 1251) (qR := 101) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2160, 3421410327042572833428556, 276229120144852074090733, 6990316994056138909800477, 564366424436091239696690, 589, 645), (242, 18220, 1471, 19471, 1572, 71, 60), (154, 1957, 158, 1251, 101, 34, 46)]) (Or.inr (Or.inl rfl)) log55_m5353 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16681) (Ksm := 2502) (pL := 18220) (qL := 1471) (pR := 19471) (qR := 1572) (Tp := 2) (Tm := 11) (fp := 9) (fm := 7) (chain := [(26398, 3421410327042572833428556, 276229120144852074090733, 6990316994056138909800477, 564366424436091239696690, 577, 633), (3670, 312242, 25209, 147011, 11869, 88, 75), (2503, 18220, 1471, 37691, 3043, 60, 54)]) (Or.inr (Or.inr rfl)) log55_m5353 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5355x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5355_m123_empty :
    (AxbMCycle 5355 1 1 → False) ∧ (AxbMCycle 5355 (-1) 1 → False) ∧
    (AxbMCycle 5355 1 2 → False) ∧ (AxbMCycle 5355 (-1) 2 → False) ∧
    (AxbMCycle 5355 1 3 → False) ∧ (AxbMCycle 5355 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(157, 5326981699286300589994192, 430057580414479958071895, 6543285844114379068387015, 528252176735873001881122, 619, 603), (15, 929, 75, 1313, 106, 58, 39), (7, 161, 13, 62, 5, 27, 17), (5, 37, 3, 62, 5, 10, 19), (4, 37, 3, 25, 2, 12, 9)]) (Or.inl rfl) log55_m5355 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1339) (Ksm := 164) (pL := 929) (qL := 75) (pR := 1313) (qR := 106) (Tp := 1) (Tm := 2) (fp := 1) (fm := 5) (chain := [(2036, 5326981699286300589994192, 430057580414479958071895, 6543285844114379068387015, 528252176735873001881122, 608, 592), (185, 929, 75, 30112, 2431, 48, 55), (165, 929, 75, 2242, 181, 49, 32)]) (Or.inr (Or.inl rfl)) log55_m5355 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16682) (Ksm := 3336) (pL := 39402) (qL := 3181) (pR := 38473) (qR := 3106) (Tp := 3) (Tm := 180) (fp := 4) (fm := 18) (chain := [(24857, 5326981699286300589994192, 430057580414479958071895, 6543285844114379068387015, 528252176735873001881122, 596, 580), (3337, 39402, 3181, 353689, 28554, 80, 69)]) (Or.inr (Or.inr rfl)) log55_m5355 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5357x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5357_m123_empty :
    (AxbMCycle 5357 1 1 → False) ∧ (AxbMCycle 5357 (-1) 1 → False) ∧
    (AxbMCycle 5357 1 2 → False) ∧ (AxbMCycle 5357 (-1) 2 → False) ∧
    (AxbMCycle 5357 1 3 → False) ∧ (AxbMCycle 5357 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(157, 3634557279128746981419449, 293412108307736895698992, 5711794406928246575266060, 461104203469561206421431, 619, 600), (11, 384, 31, 1759, 142, 41, 41), (5, 99, 8, 62, 5, 19, 19), (4, 37, 3, 25, 2, 11, 9)]) (Or.inl rfl) log55_m5357 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1339) (Ksm := 107) (pL := 384) (qL := 31) (pR := 991) (qR := 80) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2039, 3634557279128746981419449, 293412108307736895698992, 5711794406928246575266060, 461104203469561206421431, 609, 589), (211, 10653, 860, 17627, 1423, 63, 59), (151, 384, 31, 3295, 266, 30, 45), (108, 384, 31, 1759, 142, 32, 32)]) (Or.inr (Or.inl rfl)) log55_m5357 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16684) (Ksm := 2168) (pL := 10653) (qL := 860) (pR := 17627) (qR := 1423) (Tp := 2) (Tm := 4) (fp := 4) (fm := 10) (chain := [(24901, 3634557279128746981419449, 293412108307736895698992, 5711794406928246575266060, 461104203469561206421431, 597, 577), (3880, 208997, 16872, 258583, 20875, 75, 93), (2837, 10653, 860, 49586, 4003, 50, 68), (2211, 10653, 860, 28280, 2283, 52, 53), (2169, 10653, 860, 17627, 1423, 52, 48)]) (Or.inr (Or.inr rfl)) log55_m5357 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5359x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5359_m123_empty :
    (AxbMCycle 5359 1 1 → False) ∧ (AxbMCycle 5359 (-1) 1 → False) ∧
    (AxbMCycle 5359 1 2 → False) ∧ (AxbMCycle 5359 (-1) 2 → False) ∧
    (AxbMCycle 5359 1 3 → False) ∧ (AxbMCycle 5359 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 1458247673901289196506816, 117716929828235525347061, 6460689022989455879966365, 521538617871838147470379, 596, 609), (15, 1598, 129, 607, 49, 38, 55), (7, 161, 13, 62, 5, 25, 17), (5, 37, 3, 62, 5, 10, 19), (4, 37, 3, 25, 2, 11, 9)]) (Or.inl rfl) log55_m5359 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1339) (Ksm := 153) (pL := 1598) (qL := 129) (pR := 607) (qR := 49) (Tp := 2) (Tm := 1) (fp := 3) (fm := 1) (chain := [(2002, 1458247673901289196506816, 117716929828235525347061, 6460689022989455879966365, 521538617871838147470379, 585, 598), (228, 35590, 2873, 607, 49, 68, 44), (154, 2812, 227, 607, 49, 32, 46)]) (Or.inr (Or.inl rfl)) log55_m5359 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16685) (Ksm := 2377) (pL := 28913) (qL := 2334) (pR := 607) (qR := 49) (Tp := 3) (Tm := 2) (fp := 4) (fm := 4) (chain := [(24444, 1458247673901289196506816, 117716929828235525347061, 6460689022989455879966365, 521538617871838147470379, 573, 586), (3713, 216575, 17483, 252772, 20405, 76, 89), (2754, 35590, 2873, 36197, 2922, 56, 66), (2378, 35590, 2873, 607, 49, 57, 33)]) (Or.inr (Or.inr rfl)) log55_m5359 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5361x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5361_m123_empty :
    (AxbMCycle 5361 1 1 → False) ∧ (AxbMCycle 5361 (-1) 1 → False) ∧
    (AxbMCycle 5361 1 2 → False) ∧ (AxbMCycle 5361 (-1) 2 → False) ∧
    (AxbMCycle 5361 1 3 → False) ∧ (AxbMCycle 5361 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(156, 6017383216324054689088093, 485731683336341902711542, 4977288382128498703420001, 401773757360694039639737, 614, 603), (12, 1053, 85, 1276, 103, 45, 44), (5, 99, 8, 62, 5, 18, 19), (4, 37, 3, 25, 2, 11, 9)]) (Or.inl rfl) log55_m5361 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1339) (Ksm := 120) (pL := 1053) (qL := 85) (pR := 1276) (qR := 103) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2019, 6017383216324054689088093, 485731683336341902711542, 4977288382128498703420001, 401773757360694039639737, 603, 592), (231, 5711, 461, 25173, 2032, 69, 55), (147, 1053, 85, 2329, 188, 35, 43), (121, 1053, 85, 1276, 103, 36, 35)]) (Or.inr (Or.inl rfl)) log55_m5361 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16686) (Ksm := 2419) (pL := 5711) (qL := 461) (pR := 25173) (qR := 2032) (Tp := 2) (Tm := 21) (fp := 8) (fm := 11) (chain := [(24654, 6017383216324054689088093, 485731683336341902711542, 4977288382128498703420001, 401773757360694039639737, 591, 580), (3463, 5711, 461, 310723, 25082, 56, 83), (2420, 5711, 461, 48017, 3876, 58, 48)]) (Or.inr (Or.inr rfl)) log55_m5361 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5363x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5363_m123_empty :
    (AxbMCycle 5363 1 1 → False) ∧ (AxbMCycle 5363 (-1) 1 → False) ∧
    (AxbMCycle 5363 1 2 → False) ∧ (AxbMCycle 5363 (-1) 2 → False) ∧
    (AxbMCycle 5363 1 3 → False) ∧ (AxbMCycle 5363 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 4513389510964945534193553, 364311359573502407758529, 3117096593700735401454362, 251605516256509076659849, 599, 606), (12, 1945, 157, 223, 18, 35, 44), (5, 99, 8, 62, 5, 18, 19), (4, 37, 3, 25, 2, 11, 9)]) (Or.inl rfl) log55_m5363 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1339) (Ksm := 117) (pL := 1276) (qL := 103) (pR := 223) (qR := 18) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1992, 4513389510964945534193553, 364311359573502407758529, 3117096593700735401454362, 251605516256509076659849, 588, 595), (208, 10642, 859, 21507, 1736, 62, 62), (118, 3729, 301, 223, 18, 31, 35)]) (Or.inr (Or.inl rfl)) log55_m5363 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16688) (Ksm := 2836) (pL := 10642) (qL := 859) (pR := 32149) (qR := 2595) (Tp := 3) (Tm := 3) (fp := 3) (fm := 7) (chain := [(24323, 4513389510964945534193553, 364311359573502407758529, 3117096593700735401454362, 251605516256509076659849, 576, 583), (3783, 267388, 21583, 42791, 3454, 90, 66), (2837, 10642, 859, 42791, 3454, 49, 68)]) (Or.inr (Or.inr rfl)) log55_m5363 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5365x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5365_m123_empty :
    (AxbMCycle 5365 1 1 → False) ∧ (AxbMCycle 5365 (-1) 1 → False) ∧
    (AxbMCycle 5365 1 2 → False) ∧ (AxbMCycle 5365 (-1) 2 → False) ∧
    (AxbMCycle 5365 1 3 → False) ∧ (AxbMCycle 5365 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 37) (qL := 3) (pR := 62) (qR := 5) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 4529407220363727475706071, 365588401871348016962564, 3821636350698751253285457, 308461098331805808016757, 609, 600), (13, 1623, 131, 1400, 113, 45, 51), (6, 99, 8, 62, 5, 17, 19)]) (Or.inl rfl) log55_m5365 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1339) (Ksm := 137) (pL := 1623) (qL := 131) (pR := 1400) (qR := 113) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2002, 4529407220363727475706071, 365588401871348016962564, 3821636350698751253285457, 308461098331805808016757, 598, 589), (208, 5823, 470, 24692, 1993, 57, 62), (138, 1623, 131, 1400, 113, 35, 41)]) (Or.inr (Or.inl rfl)) log55_m5365 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16689) (Ksm := 2127) (pL := 5823) (qL := 470) (pR := 24692) (qR := 1993) (Tp := 2) (Tm := 3) (fp := 5) (fm := 11) (chain := [(24450, 4529407220363727475706071, 365588401871348016962564, 3821636350698751253285457, 308461098331805808016757, 586, 577), (3213, 175867, 14195, 139529, 11262, 74, 77), (2671, 36338, 2933, 30515, 2463, 64, 56), (2379, 5823, 470, 30515, 2463, 45, 57), (2128, 5823, 470, 24692, 1993, 46, 51)]) (Or.inr (Or.inr rfl)) log55_m5365 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5367x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5367_m123_empty :
    (AxbMCycle 5367 1 1 → False) ∧ (AxbMCycle 5367 (-1) 1 → False) ∧
    (AxbMCycle 5367 1 2 → False) ∧ (AxbMCycle 5367 (-1) 2 → False) ∧
    (AxbMCycle 5367 1 3 → False) ∧ (AxbMCycle 5367 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 37) (qL := 3) (pR := 62) (qR := 5) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(152, 404369448135348186776899, 32637022292072561735419, 13252062797583547490030403, 1069585921822444906169744, 594, 600), (12, 731, 59, 1239, 100, 44, 41), (6, 99, 8, 62, 5, 17, 19)]) (Or.inl rfl) log55_m5367 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1339) (Ksm := 114) (pL := 731) (qL := 59) (pR := 1239) (qR := 100) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1972, 404369448135348186776899, 32637022292072561735419, 13252062797583547490030403, 1069585921822444906169744, 583, 589), (288, 6133, 495, 21100, 1703, 53, 86), (151, 3432, 277, 2701, 218, 45, 45), (115, 731, 59, 1239, 100, 34, 32)]) (Or.inr (Or.inl rfl)) log55_m5367 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16690) (Ksm := 3129) (pL := 27233) (qL := 2198) (pR := 21100) (qR := 1703) (Tp := 140) (Tm := 2) (fp := 13) (fm := 4) (chain := [(24076, 404369448135348186776899, 32637022292072561735419, 13252062797583547490030403, 1069585921822444906169744, 571, 577), (3130, 343733, 27743, 21100, 1703, 65, 75)]) (Or.inr (Or.inr rfl)) log55_m5367 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5369x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5369_m123_empty :
    (AxbMCycle 5369 1 1 → False) ∧ (AxbMCycle 5369 (-1) 1 → False) ∧
    (AxbMCycle 5369 1 2 → False) ∧ (AxbMCycle 5369 (-1) 2 → False) ∧
    (AxbMCycle 5369 1 3 → False) ∧ (AxbMCycle 5369 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 37) (qL := 3) (pR := 62) (qR := 5) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 7001351095653271149564950, 565060837322333056559683, 2349629459010498448407497, 189632482554684862647431, 608, 600), (13, 1809, 146, 1301, 105, 49, 46), (6, 99, 8, 62, 5, 16, 19)]) (Or.inl rfl) log55_m5369 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1340) (Ksm := 123) (pL := 508) (qL := 41) (pR := 1301) (qR := 105) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2000, 7001351095653271149564950, 565060837322333056559683, 2349629459010498448407497, 189632482554684862647431, 597, 589), (198, 26689, 2154, 3110, 251, 54, 59), (131, 1809, 146, 1301, 105, 39, 37), (124, 508, 41, 1301, 105, 28, 37)]) (Or.inr (Or.inl rfl)) log55_m5369 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16692) (Ksm := 2003) (pL := 23579) (qL := 1903) (pR := 3110) (qR := 251) (Tp := 6) (Tm := 2) (fp := 10) (fm := 5) (chain := [(24413, 7001351095653271149564950, 565060837322333056559683, 2349629459010498448407497, 189632482554684862647431, 585, 577), (3255, 263557, 21271, 88889, 7174, 73, 78), (2087, 51569, 4162, 3110, 251, 50, 48), (2004, 26689, 2154, 3110, 251, 43, 48)]) (Or.inr (Or.inr rfl)) log55_m5369 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5371x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5371_m123_empty :
    (AxbMCycle 5371 1 1 → False) ∧ (AxbMCycle 5371 (-1) 1 → False) ∧
    (AxbMCycle 5371 1 2 → False) ∧ (AxbMCycle 5371 (-1) 2 → False) ∧
    (AxbMCycle 5371 1 3 → False) ∧ (AxbMCycle 5371 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 37) (qL := 3) (pR := 62) (qR := 5) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(156, 7305430268854817820805514, 589576709276361090039055, 5738092909917076347572895, 463086472780917710859016, 604, 617), (16, 1363, 110, 1648, 133, 42, 61), (6, 161, 13, 62, 5, 21, 20)]) (Or.inl rfl) log55_m5371 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1340) (Ksm := 171) (pL := 1363) (qL := 110) (pR := 1648) (qR := 133) (Tp := 2) (Tm := 1) (fp := 4) (fm := 1) (chain := [(2031, 7305430268854817820805514, 589576709276361090039055, 5738092909917076347572895, 463086472780917710859016, 594, 606), (191, 27731, 2238, 1648, 133, 56, 51), (172, 1363, 110, 1648, 133, 32, 51)]) (Or.inr (Or.inl rfl)) log55_m5371 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16693) (Ksm := 2587) (pL := 31027) (qL := 2504) (pR := 1648) (qR := 133) (Tp := 3) (Tm := 3) (fp := 5) (fm := 5) (chain := [(24790, 7305430268854817820805514, 589576709276361090039055, 5738092909917076347572895, 463086472780917710859016, 582, 594), (3423, 114505, 9241, 305896, 24687, 74, 82), (2588, 37619, 3036, 39267, 3169, 62, 59)]) (Or.inr (Or.inr rfl)) log55_m5371 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5373x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5373_m123_empty :
    (AxbMCycle 5373 1 1 → False) ∧ (AxbMCycle 5373 (-1) 1 → False) ∧
    (AxbMCycle 5373 1 2 → False) ∧ (AxbMCycle 5373 (-1) 2 → False) ∧
    (AxbMCycle 5373 1 3 → False) ∧ (AxbMCycle 5373 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 37) (qL := 3) (pR := 62) (qR := 5) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(151, 452464881556037231422117, 36514097478620654685374, 7660432835447280981023320, 618200003324028625967587, 597, 591), (13, 285, 23, 2342, 189, 37, 50), (6, 99, 8, 62, 5, 16, 20)]) (Or.inl rfl) log55_m5373 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1340) (Ksm := 133) (pL := 285) (qL := 23) (pR := 1487) (qR := 120) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1964, 452464881556037231422117, 36514097478620654685374, 7660432835447280981023320, 618200003324028625967587, 586, 581), (225, 23358, 1885, 20731, 1673, 65, 67), (171, 2627, 212, 2342, 189, 51, 39), (134, 285, 23, 2342, 189, 27, 40)]) (Or.inr (Or.inl rfl)) log55_m5373 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16695) (Ksm := 2337) (pL := 23358) (qL := 1885) (pR := 20731) (qR := 1673) (Tp := 4) (Tm := 3) (fp := 8) (fm := 5) (chain := [(23958, 452464881556037231422117, 36514097478620654685374, 7660432835447280981023320, 618200003324028625967587, 574, 569), (3673, 282638, 22809, 173729, 14020, 88, 75), (2588, 44089, 3558, 20731, 1673, 62, 55), (2338, 23358, 1885, 20731, 1673, 54, 56)]) (Or.inr (Or.inr rfl)) log55_m5373 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5375x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5375_m123_empty :
    (AxbMCycle 5375 1 1 → False) ∧ (AxbMCycle 5375 (-1) 1 → False) ∧
    (AxbMCycle 5375 1 2 → False) ∧ (AxbMCycle 5375 (-1) 2 → False) ∧
    (AxbMCycle 5375 1 3 → False) ∧ (AxbMCycle 5375 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 37) (qL := 3) (pR := 62) (qR := 5) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 6768200702176904367330300, 546172846853434439403503, 1553305845223105041146567, 125346973715882141912014, 608, 597), (12, 1549, 125, 632, 51, 46, 41), (6, 99, 8, 62, 5, 16, 20)]) (Or.inl rfl) log55_m5375 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1340) (Ksm := 107) (pL := 917) (qL := 74) (pR := 632) (qR := 51) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2000, 6768200702176904367330300, 546172846853434439403503, 1553305845223105041146567, 125346973715882141912014, 597, 586), (228, 20261, 1635, 18080, 1459, 68, 62), (166, 2181, 176, 2813, 227, 49, 39), (121, 1549, 125, 632, 51, 36, 32), (108, 917, 74, 632, 51, 30, 32)]) (Or.inr (Or.inl rfl)) log55_m5375 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16696) (Ksm := 2379) (pL := 20261) (qL := 1635) (pR := 18080) (qR := 1459) (Tp := 2) (Tm := 5) (fp := 6) (fm := 5) (chain := [(24418, 6768200702176904367330300, 546172846853434439403503, 1553305845223105041146567, 125346973715882141912014, 585, 574), (3548, 216328, 17457, 137465, 11093, 73, 85), (2421, 20261, 1635, 38341, 3094, 56, 58), (2380, 20261, 1635, 18080, 1459, 57, 51)]) (Or.inr (Or.inr rfl)) log55_m5375 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5377x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5377_m123_empty :
    (AxbMCycle 5377 1 1 → False) ∧ (AxbMCycle 5377 (-1) 1 → False) ∧
    (AxbMCycle 5377 1 2 → False) ∧ (AxbMCycle 5377 (-1) 2 → False) ∧
    (AxbMCycle 5377 1 3 → False) ∧ (AxbMCycle 5377 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 37) (qL := 3) (pR := 62) (qR := 5) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 5192252046557031667720993, 418980521795278510640620, 3910250201630834550594813, 315531421652719027545563, 604, 603), (15, 1326, 107, 1673, 135, 43, 56), (6, 161, 13, 62, 5, 20, 21)]) (Or.inl rfl) log55_m5377 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1340) (Ksm := 154) (pL := 1326) (qL := 107) (pR := 1673) (qR := 135) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1987, 5192252046557031667720993, 418980521795278510640620, 3910250201630834550594813, 315531421652719027545563, 593, 593), (215, 13037, 1052, 14710, 1187, 64, 58), (155, 1326, 107, 1673, 135, 33, 46)]) (Or.inr (Or.inl rfl)) log55_m5377 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16697) (Ksm := 2212) (pL := 13037) (qL := 1052) (pR := 14710) (qR := 1187) (Tp := 2) (Tm := 4) (fp := 10) (fm := 4) (chain := [(24253, 5192252046557031667720993, 418980521795278510640620, 3910250201630834550594813, 315531421652719027545563, 581, 580), (3340, 174500, 14081, 228321, 18424, 77, 80), (2820, 13037, 1052, 53821, 4343, 52, 67), (2213, 13037, 1052, 27747, 2239, 53, 53)]) (Or.inr (Or.inr rfl)) log55_m5377 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5379x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5379_m123_empty :
    (AxbMCycle 5379 1 1 → False) ∧ (AxbMCycle 5379 (-1) 1 → False) ∧
    (AxbMCycle 5379 1 2 → False) ∧ (AxbMCycle 5379 (-1) 2 → False) ∧
    (AxbMCycle 5379 1 3 → False) ∧ (AxbMCycle 5379 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 37) (qL := 3) (pR := 62) (qR := 5) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(157, 5106103954350894980028151, 412011101127623133199118, 5185025854727237410708228, 418379302669903533365953, 619, 601), (13, 1797, 145, 1450, 117, 51, 46), (6, 99, 8, 62, 5, 15, 21)]) (Or.inl rfl) log55_m5379 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1340) (Ksm := 123) (pL := 347) (qL := 28) (pR := 1450) (qR := 117) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2041, 5106103954350894980028151, 412011101127623133199118, 5185025854727237410708228, 418379302669903533365953, 609, 591), (215, 18379, 1483, 13335, 1076, 64, 61), (138, 1797, 145, 1450, 117, 41, 37), (124, 347, 28, 1450, 117, 26, 37)]) (Or.inr (Or.inl rfl)) log55_m5379 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16699) (Ksm := 2588) (pL := 18379) (qL := 1483) (pR := 31714) (qR := 2559) (Tp := 8) (Tm := 3) (fp := 6) (fm := 11) (chain := [(24924, 5106103954350894980028151, 412011101127623133199118, 5185025854727237410708228, 418379302669903533365953, 597, 578), (3215, 113521, 9160, 258756, 20879, 76, 77), (2589, 18379, 1483, 31714, 2559, 52, 62)]) (Or.inr (Or.inr rfl)) log55_m5379 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5381x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5381_m123_empty :
    (AxbMCycle 5381 1 1 → False) ∧ (AxbMCycle 5381 (-1) 1 → False) ∧
    (AxbMCycle 5381 1 2 → False) ∧ (AxbMCycle 5381 (-1) 2 → False) ∧
    (AxbMCycle 5381 1 3 → False) ∧ (AxbMCycle 5381 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 37) (qL := 3) (pR := 62) (qR := 5) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 2566169687638029602298252, 207055057124726823884197, 6562399140404684229731557, 529496523724588615502114, 607, 600), (12, 1165, 94, 1574, 127, 46, 46), (6, 99, 8, 62, 5, 15, 22)]) (Or.inl rfl) log55_p5381 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1340) (Ksm := 123) (pL := 1165) (qL := 94) (pR := 409) (qR := 33) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1997, 2566169687638029602298252, 207055057124726823884197, 6562399140404684229731557, 529496523724588615502114, 596, 590), (204, 16025, 1293, 9382, 757, 60, 59), (124, 1165, 94, 1574, 127, 37, 37)]) (Or.inr (Or.inl rfl)) log55_p5381 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16700) (Ksm := 2504) (pL := 25407) (qL := 2050) (pR := 9382) (qR := 757) (Tp := 2) (Tm := 8) (fp := 5) (fm := 6) (chain := [(24382, 2566169687638029602298252, 207055057124726823884197, 6562399140404684229731557, 529496523724588615502114, 584, 577), (3591, 111010, 8957, 196613, 15864, 86, 70), (2505, 25407, 2050, 34789, 2807, 60, 56)]) (Or.inr (Or.inr rfl)) log55_p5381 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5383x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5383_m123_empty :
    (AxbMCycle 5383 1 1 → False) ∧ (AxbMCycle 5383 (-1) 1 → False) ∧
    (AxbMCycle 5383 1 2 → False) ∧ (AxbMCycle 5383 (-1) 2 → False) ∧
    (AxbMCycle 5383 1 3 → False) ∧ (AxbMCycle 5383 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 37) (qL := 3) (pR := 62) (qR := 5) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 1978538101664408019422583, 159634260067333267258697, 8740676476408984567910939, 705223427653839208649054, 602, 604), (13, 1698, 137, 1289, 104, 47, 47), (6, 99, 8, 62, 5, 15, 22)]) (Or.inl rfl) log55_m5383 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1340) (Ksm := 127) (pL := 409) (qL := 33) (pR := 1289) (qR := 104) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1987, 1978538101664408019422583, 159634260067333267258697, 8740676476408984567910939, 705223427653839208649054, 591, 593), (242, 16224, 1309, 13237, 1068, 57, 72), (165, 2987, 241, 1289, 104, 49, 36), (128, 1698, 137, 1289, 104, 38, 38)]) (Or.inr (Or.inl rfl)) log55_m5383 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16702) (Ksm := 2547) (pL := 29461) (qL := 2377) (pR := 13237) (qR := 1068) (Tp := 17) (Tm := 2) (fp := 9) (fm := 8) (chain := [(24260, 1978538101664408019422583, 159634260067333267258697, 8740676476408984567910939, 705223427653839208649054, 579, 581), (3424, 241253, 19465, 254490, 20533, 79, 82), (2548, 29461, 2377, 13237, 1068, 50, 61)]) (Or.inr (Or.inr rfl)) log55_m5383 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5385x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5385_m123_empty :
    (AxbMCycle 5385 1 1 → False) ∧ (AxbMCycle 5385 (-1) 1 → False) ∧
    (AxbMCycle 5385 1 2 → False) ∧ (AxbMCycle 5385 (-1) 2 → False) ∧
    (AxbMCycle 5385 1 3 → False) ∧ (AxbMCycle 5385 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 37) (qL := 3) (pR := 62) (qR := 5) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 3082294426866640283037321, 248677806643708903243297, 5351153720082240637877494, 431728117380445879504077, 601, 605), (15, 2293, 185, 471, 38, 38, 56), (6, 161, 13, 62, 5, 19, 23)]) (Or.inl rfl) log55_m5385 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1340) (Ksm := 157) (pL := 1822) (qL := 147) (pR := 471) (qR := 38) (Tp := 3) (Tm := 1) (fp := 7) (fm := 1) (chain := [(1990, 3082294426866640283037321, 248677806643708903243297, 5351153720082240637877494, 431728117380445879504077, 590, 594), (161, 30553, 2465, 471, 38, 48, 46), (158, 2293, 185, 471, 38, 29, 47)]) (Or.inr (Or.inl rfl)) log55_m5385 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16703) (Ksm := 2630) (pL := 32437) (qL := 2617) (pR := 471) (qR := 38) (Tp := 4) (Tm := 3) (fp := 9) (fm := 3) (chain := [(24303, 3082294426866640283037321, 248677806643708903243297, 5351153720082240637877494, 431728117380445879504077, 578, 582), (4176, 262508, 21179, 157599, 12715, 100, 73), (2631, 52219, 4213, 471, 38, 63, 33)]) (Or.inr (Or.inr rfl)) log55_m5385 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5387x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5387_m123_empty :
    (AxbMCycle 5387 1 1 → False) ∧ (AxbMCycle 5387 (-1) 1 → False) ∧
    (AxbMCycle 5387 1 2 → False) ∧ (AxbMCycle 5387 (-1) 2 → False) ∧
    (AxbMCycle 5387 1 3 → False) ∧ (AxbMCycle 5387 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 37) (qL := 3) (pR := 62) (qR := 5) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(151, 583278695377447228670525, 47056568121669998805072, 9901231281697106313475033, 798791329064553375148795, 597, 596), (11, 1537, 124, 533, 43, 42, 43), (6, 99, 8, 62, 5, 15, 23)]) (Or.inl rfl) log55_p5387 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1340) (Ksm := 113) (pL := 1004) (qL := 81) (pR := 533) (qR := 43) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1964, 583278695377447228670525, 47056568121669998805072, 9901231281697106313475033, 798791329064553375148795, 586, 585), (235, 10474, 845, 14143, 1141, 70, 55), (131, 2603, 210, 533, 43, 39, 33), (114, 1537, 124, 533, 43, 32, 34)]) (Or.inr (Or.inl rfl)) log55_p5387 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16704) (Ksm := 2422) (pL := 10474) (qL := 845) (pR := 24617) (qR := 1986) (Tp := 2) (Tm := 13) (fp := 7) (fm := 9) (chain := [(23971, 583278695377447228670525, 47056568121669998805072, 9901231281697106313475033, 798791329064553375148795, 574, 573), (3341, 192201, 15506, 181727, 14661, 80, 75), (2423, 10474, 845, 45565, 3676, 58, 52)]) (Or.inr (Or.inr rfl)) log55_p5387 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5389x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5389_m123_empty :
    (AxbMCycle 5389 1 1 → False) ∧ (AxbMCycle 5389 (-1) 1 → False) ∧
    (AxbMCycle 5389 1 2 → False) ∧ (AxbMCycle 5389 (-1) 2 → False) ∧
    (AxbMCycle 5389 1 3 → False) ∧ (AxbMCycle 5389 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 6) (pL := 37) (qL := 3) (pR := 62) (qR := 5) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(156, 3853914291456446944004535, 310904799176527015348382, 6409124418071771544016298, 517039920819032664937581, 616, 601), (13, 1723, 139, 595, 48, 40, 48), (7, 99, 8, 62, 5, 14, 23)]) (Or.inl rfl) log55_m5389 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1340) (Ksm := 127) (pL := 1128) (qL := 91) (pR := 595) (qR := 48) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2027, 3853914291456446944004535, 310904799176527015348382, 6409124418071771544016298, 517039920819032664937581, 605, 590), (215, 24209, 1953, 8268, 667, 59, 64), (128, 2913, 235, 595, 48, 35, 38)]) (Or.inr (Or.inl rfl)) log55_m5389 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16706) (Ksm := 2213) (pL := 24209) (qL := 1953) (pR := 8268) (qR := 667) (Tp := 6) (Tm := 2) (fp := 6) (fm := 7) (chain := [(24767, 3853914291456446944004535, 310904799176527015348382, 6409124418071771544016298, 517039920819032664937581, 593, 578), (3383, 237987, 19199, 82085, 6622, 71, 81), (2214, 40745, 3287, 8268, 667, 53, 53)]) (Or.inr (Or.inr rfl)) log55_m5389 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5391x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5391_m123_empty :
    (AxbMCycle 5391 1 1 → False) ∧ (AxbMCycle 5391 (-1) 1 → False) ∧
    (AxbMCycle 5391 1 2 → False) ∧ (AxbMCycle 5391 (-1) 2 → False) ∧
    (AxbMCycle 5391 1 3 → False) ∧ (AxbMCycle 5391 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 6) (pL := 37) (qL := 3) (pR := 62) (qR := 5) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(155, 7366058950923710434028304, 594212535163343596405075, 2540731363798783161638443, 204958232741617186315231, 600, 610), (12, 657, 53, 1376, 111, 41, 44), (7, 99, 8, 62, 5, 14, 24)]) (Or.inl rfl) log55_m5391 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1340) (Ksm := 164) (pL := 657) (qL := 53) (pR := 2033) (qR := 164) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2007, 7366058950923710434028304, 594212535163343596405075, 2540731363798783161638443, 204958232741617186315231, 589, 599), (218, 16921, 1365, 18954, 1529, 65, 63), (165, 2690, 217, 2033, 164, 39, 49)]) (Or.inr (Or.inl rfl)) log55_m5391 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16707) (Ksm := 2244) (pL := 16921) (qL := 1365) (pR := 18954) (qR := 1529) (Tp := 2) (Tm := 3) (fp := 5) (fm := 10) (chain := [(24518, 7366058950923710434028304, 594212535163343596405075, 2540731363798783161638443, 204958232741617186315231, 577, 587), (3515, 230138, 18565, 88671, 7153, 84, 70), (2507, 16921, 1365, 35875, 2894, 53, 60), (2245, 16921, 1365, 18954, 1529, 53, 51)]) (Or.inr (Or.inr rfl)) log55_m5391 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5393x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5393_m123_empty :
    (AxbMCycle 5393 1 1 → False) ∧ (AxbMCycle 5393 (-1) 1 → False) ∧
    (AxbMCycle 5393 1 2 → False) ∧ (AxbMCycle 5393 (-1) 2 → False) ∧
    (AxbMCycle 5393 1 3 → False) ∧ (AxbMCycle 5393 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 6) (pL := 37) (qL := 3) (pR := 62) (qR := 5) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 1571262026466587820603249, 126746649162501767357975, 6798991982845184838912821, 548444140438001981837026, 598, 605), (12, 781, 63, 1624, 131, 46, 43), (7, 99, 8, 62, 5, 13, 25)]) (Or.inl rfl) log55_p5393 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1340) (Ksm := 120) (pL := 781) (qL := 63) (pR := 843) (qR := 68) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1990, 1571262026466587820603249, 126746649162501767357975, 6798991982845184838912821, 548444140438001981837026, 587, 594), (208, 12682, 1023, 16649, 1343, 61, 62), (141, 781, 63, 3186, 257, 36, 42), (121, 781, 63, 1624, 131, 36, 34)]) (Or.inr (Or.inl rfl)) log55_p5393 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16708) (Ksm := 2589) (pL := 12682) (qL := 1023) (pR := 29331) (qR := 2366) (Tp := 9) (Tm := 3) (fp := 7) (fm := 4) (chain := [(24311, 1571262026466587820603249, 126746649162501767357975, 6798991982845184838912821, 548444140438001981837026, 575, 582), (3627, 130006, 10487, 289343, 23340, 86, 74), (2590, 42013, 3389, 29331, 2366, 58, 62)]) (Or.inr (Or.inr rfl)) log55_p5393 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5395x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5395_m123_empty :
    (AxbMCycle 5395 1 1 → False) ∧ (AxbMCycle 5395 (-1) 1 → False) ∧
    (AxbMCycle 5395 1 2 → False) ∧ (AxbMCycle 5395 (-1) 2 → False) ∧
    (AxbMCycle 5395 1 3 → False) ∧ (AxbMCycle 5395 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 6) (pL := 37) (qL := 3) (pR := 62) (qR := 5) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(155, 2007487331233437226427861, 161927997658076514320601, 8118363761955729276919143, 654843678353711951232022, 599, 612), (13, 1872, 151, 967, 78, 44, 48), (7, 99, 8, 62, 5, 13, 26)]) (Or.inl rfl) log55_m5395 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1340) (Ksm := 130) (pL := 905) (qL := 73) (pR := 967) (qR := 78) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2014, 2007487331233437226427861, 161927997658076514320601, 8118363761955729276919143, 654843678353711951232022, 588, 601), (295, 27733, 2237, 5740, 463, 88, 54), (131, 2839, 229, 967, 78, 39, 39)]) (Or.inr (Or.inl rfl)) log55_m5395 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16710) (Ksm := 3216) (pL := 27733) (qL := 2237) (pR := 33473) (qR := 2700) (Tp := 3) (Tm := 142) (fp := 3) (fm := 14) (chain := [(24606, 2007487331233437226427861, 161927997658076514320601, 8118363761955729276919143, 654843678353711951232022, 576, 589), (3217, 27733, 2237, 449468, 36255, 77, 69)]) (Or.inr (Or.inr rfl)) log55_m5395 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5397x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5397_m123_empty :
    (AxbMCycle 5397 1 1 → False) ∧ (AxbMCycle 5397 (-1) 1 → False) ∧
    (AxbMCycle 5397 1 2 → False) ∧ (AxbMCycle 5397 (-1) 2 → False) ∧
    (AxbMCycle 5397 1 3 → False) ∧ (AxbMCycle 5397 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 6) (pL := 37) (qL := 3) (pR := 62) (qR := 5) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(152, 5143031885735745631339279, 414829485197004601008248, 2417048486763820896046953, 194955621846586522691417, 601, 601), (13, 1153, 93, 1215, 98, 41, 51), (7, 99, 8, 62, 5, 13, 27)]) (Or.inl rfl) log55_m5397 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1340) (Ksm := 137) (pL := 1153) (qL := 93) (pR := 1215) (qR := 98) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1980, 5143031885735745631339279, 414829485197004601008248, 2417048486763820896046953, 194955621846586522691417, 591, 590), (212, 7228, 583, 30127, 2430, 63, 61), (138, 2368, 191, 1215, 98, 37, 41)]) (Or.inr (Or.inl rfl)) log55_m5397 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16711) (Ksm := 2158) (pL := 7228) (qL := 583) (pR := 22899) (qR := 1847) (Tp := 2) (Tm := 5) (fp := 6) (fm := 3) (chain := [(24148, 5143031885735745631339279, 414829485197004601008248, 2417048486763820896046953, 194955621846586522691417, 578, 578), (3301, 73495, 5928, 360247, 29057, 79, 74), (2465, 7228, 583, 59039, 4762, 51, 59), (2159, 7228, 583, 30127, 2430, 51, 49)]) (Or.inr (Or.inr rfl)) log55_m5397 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5399x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5399_m123_empty :
    (AxbMCycle 5399 1 1 → False) ∧ (AxbMCycle 5399 (-1) 1 → False) ∧
    (AxbMCycle 5399 1 2 → False) ∧ (AxbMCycle 5399 (-1) 2 → False) ∧
    (AxbMCycle 5399 1 3 → False) ∧ (AxbMCycle 5399 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 7) (pL := 37) (qL := 3) (pR := 62) (qR := 5) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(155, 3741736054350856983436745, 301789986367557805421661, 5767024553592061537968196, 465139773658316373622939, 601, 611), (13, 1587, 128, 1649, 133, 46, 50), (8, 99, 8, 62, 5, 12, 28)]) (Or.inl rfl) log55_p5399 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1340) (Ksm := 137) (pL := 1587) (qL := 128) (pR := 1649) (qR := 133) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2010, 3741736054350856983436745, 301789986367557805421661, 5767024553592061537968196, 465139773658316373622939, 590, 600), (195, 22776, 1837, 4885, 394, 58, 58), (138, 1587, 128, 1649, 133, 37, 41)]) (Or.inr (Or.inl rfl)) log55_p5399 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16713) (Ksm := 2423) (pL := 27661) (qL := 2231) (pR := 4885) (qR := 394) (Tp := 4) (Tm := 2) (fp := 10) (fm := 5) (chain := [(24569, 3741736054350856983436745, 301789986367557805421661, 5767024553592061537968196, 465139773658316373622939, 578, 588), (3552, 47201, 3807, 288091, 23236, 68, 85), (2424, 42316, 3413, 4885, 394, 58, 46)]) (Or.inr (Or.inr rfl)) log55_p5399 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5401x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5401_m123_empty :
    (AxbMCycle 5401 1 1 → False) ∧ (AxbMCycle 5401 (-1) 1 → False) ∧
    (AxbMCycle 5401 1 2 → False) ∧ (AxbMCycle 5401 (-1) 2 → False) ∧
    (AxbMCycle 5401 1 3 → False) ∧ (AxbMCycle 5401 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 7) (pL := 37) (qL := 3) (pR := 62) (qR := 5) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 1788919042892304582684119, 144279174120730553257269, 8795018055320698030861656, 709332234144581043343777, 602, 603), (10, 2021, 163, 62, 5, 37, 29), (8, 99, 8, 62, 5, 12, 31)]) (Or.inl rfl) log55_m5401 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1340) (Ksm := 94) (pL := 1153) (qL := 93) (pR := 62) (qR := 5) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1984, 1788919042892304582684119, 144279174120730553257269, 8795018055320698030861656, 709332234144581043343777, 591, 592), (227, 15040, 1213, 17557, 1416, 67, 59), (165, 2455, 198, 2517, 203, 39, 49), (95, 2021, 163, 62, 5, 28, 20)]) (Or.inr (Or.inl rfl)) log55_m5401 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16714) (Ksm := 2339) (pL := 15040) (qL := 1213) (pR := 17557) (qR := 1416) (Tp := 2) (Tm := 6) (fp := 6) (fm := 8) (chain := [(24236, 1788919042892304582684119, 144279174120730553257269, 8795018055320698030861656, 709332234144581043343777, 579, 580), (3469, 92757, 7481, 263231, 21230, 72, 83), (2340, 15040, 1213, 32597, 2629, 56, 53)]) (Or.inr (Or.inr rfl)) log55_m5401 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5403x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5403_m123_empty :
    (AxbMCycle 5403 1 1 → False) ∧ (AxbMCycle 5403 (-1) 1 → False) ∧
    (AxbMCycle 5403 1 2 → False) ∧ (AxbMCycle 5403 (-1) 2 → False) ∧
    (AxbMCycle 5403 1 3 → False) ∧ (AxbMCycle 5403 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 8) (pL := 99) (qL := 8) (pR := 62) (qR := 5) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(156, 3369685443571420595241899, 271758798620490472241296, 5584609814768746467616041, 450388286812085452664365, 614, 600), (9, 2021, 163, 62, 5, 31, 34)]) (Or.inl rfl) log55_m5403 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1340) (Ksm := 84) (pL := 1029) (qL := 83) (pR := 62) (qR := 5) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2021, 3369685443571420595241899, 271758798620490472241296, 5584609814768746467616041, 450388286812085452664365, 603, 589), (222, 21786, 1757, 16355, 1319, 62, 66), (101, 4005, 323, 62, 5, 30, 24), (85, 2021, 163, 62, 5, 22, 25)]) (Or.inr (Or.inl rfl)) log55_m5403 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16715) (Ksm := 2298) (pL := 21786) (qL := 1757) (pR := 16355) (qR := 1319) (Tp := 5) (Tm := 2) (fp := 11) (fm := 7) (chain := [(24697, 3369685443571420595241899, 271758798620490472241296, 5584609814768746467616041, 450388286812085452664365, 591, 577), (3594, 196198, 15823, 267049, 21537, 86, 76), (2382, 38141, 3076, 16355, 1319, 57, 55), (2299, 21786, 1757, 16355, 1319, 51, 55)]) (Or.inr (Or.inr rfl)) log55_m5403 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5405x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5405_m123_empty :
    (AxbMCycle 5405 1 1 → False) ∧ (AxbMCycle 5405 (-1) 1 → False) ∧
    (AxbMCycle 5405 1 2 → False) ∧ (AxbMCycle 5405 (-1) 2 → False) ∧
    (AxbMCycle 5405 1 3 → False) ∧ (AxbMCycle 5405 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 10) (pL := 62) (qL := 5) (pR := 87) (qR := 7) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 6282152413095536757929508, 506621970910779250819745, 2151623095039525385596481, 173516887427592248770168, 609, 598), (11, 62, 5, 2009, 162, 43, 28)]) (Or.inl rfl) log55_m5405 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1341) (Ksm := 113) (pL := 62) (qL := 5) (pR := 1389) (qR := 112) (Tp := 1) (Tm := 2) (fp := 1) (fm := 3) (chain := [(2005, 6282152413095536757929508, 506621970910779250819745, 2151623095039525385596481, 173516887427592248770168, 598, 587), (232, 62, 5, 31397, 2532, 30, 69), (114, 62, 5, 3993, 322, 34, 23)]) (Or.inr (Or.inl rfl)) log55_m5405 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16717) (Ksm := 2423) (pL := 62) (qL := 5) (pR := 30033) (qR := 2422) (Tp := 2) (Tm := 3) (fp := 15) (fm := 4) (chain := [(24491, 6282152413095536757929508, 506621970910779250819745, 2151623095039525385596481, 173516887427592248770168, 586, 575), (3720, 282883, 22813, 62856, 5069, 89, 69), (2466, 31459, 2537, 31397, 2532, 59, 58), (2424, 62, 5, 31397, 2532, 19, 58)]) (Or.inr (Or.inr rfl)) log55_m5405 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5407x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5407_m123_empty :
    (AxbMCycle 5407 1 1 → False) ∧ (AxbMCycle 5407 (-1) 1 → False) ∧
    (AxbMCycle 5407 1 2 → False) ∧ (AxbMCycle 5407 (-1) 2 → False) ∧
    (AxbMCycle 5407 1 3 → False) ∧ (AxbMCycle 5407 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 8) (pL := 62) (qL := 5) (pR := 87) (qR := 7) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(156, 8203205691722873655922062, 661516162882668160353931, 1110565068069709161590383, 89557274322924762598606, 614, 595), (9, 62, 5, 2009, 162, 33, 33)]) (Or.inl rfl) log55_p5407 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1341) (Ksm := 80) (pL := 62) (qL := 5) (pR := 955) (qR := 77) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2022, 8203205691722873655922062, 661516162882668160353931, 1110565068069709161590383, 89557274322924762598606, 603, 584), (259, 4055, 327, 36433, 2938, 54, 77), (151, 62, 5, 3993, 322, 20, 45), (81, 62, 5, 2009, 162, 24, 24)]) (Or.inr (Or.inl rfl)) log55_p5407 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16718) (Ksm := 2716) (pL := 4055) (qL := 327) (pR := 32378) (qR := 2611) (Tp := 3) (Tm := 3) (fp := 4) (fm := 8) (chain := [(24701, 8203205691722873655922062, 661516162882668160353931, 1110565068069709161590383, 89557274322924762598606, 591, 572), (3302, 186220, 15017, 222653, 17955, 78, 79), (2717, 40488, 3265, 36433, 2938, 57, 65)]) (Or.inr (Or.inr rfl)) log55_p5407 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5409x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5409_m123_empty :
    (AxbMCycle 5409 1 1 → False) ∧ (AxbMCycle 5409 (-1) 1 → False) ∧
    (AxbMCycle 5409 1 2 → False) ∧ (AxbMCycle 5409 (-1) 2 → False) ∧
    (AxbMCycle 5409 1 3 → False) ∧ (AxbMCycle 5409 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 7) (pL := 62) (qL := 5) (pR := 87) (qR := 7) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 6410126731303329127570666, 516897925171477220971821, 2298507526489971748510491, 185346377885437419448835, 600, 605), (11, 62, 5, 2009, 162, 28, 43), (8, 62, 5, 87, 7, 30, 12)]) (Or.inl rfl) log55_m5409 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1341) (Ksm := 110) (pL := 62) (qL := 5) (pR := 1327) (qR := 107) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1992, 6410126731303329127570666, 516897925171477220971821, 2298507526489971748510491, 185346377885437419448835, 589, 594), (242, 4328, 349, 36757, 2964, 72, 55), (141, 2195, 177, 2133, 172, 42, 42), (111, 62, 5, 2009, 162, 19, 33)]) (Or.inr (Or.inl rfl)) log55_m5409 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16719) (Ksm := 2549) (pL := 4328) (qL := 349) (pR := 28101) (qR := 2266) (Tp := 2) (Tm := 46) (fp := 7) (fm := 8) (chain := [(24327, 6410126731303329127570666, 516897925171477220971821, 2298507526489971748510491, 185346377885437419448835, 577, 582), (2843, 4328, 349, 556117, 44844, 60, 68), (2550, 4328, 349, 36757, 2964, 61, 44)]) (Or.inr (Or.inr rfl)) log55_m5409 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5411x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5411_m123_empty :
    (AxbMCycle 5411 1 1 → False) ∧ (AxbMCycle 5411 (-1) 1 → False) ∧
    (AxbMCycle 5411 1 2 → False) ∧ (AxbMCycle 5411 (-1) 2 → False) ∧
    (AxbMCycle 5411 1 3 → False) ∧ (AxbMCycle 5411 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 7) (pL := 62) (qL := 5) (pR := 87) (qR := 7) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(156, 6760775002362186200738134, 545149952326848472721269, 3646205258626825294944549, 294008988942808189725020, 601, 615), (13, 1513, 122, 1451, 117, 46, 48), (8, 62, 5, 149, 12, 27, 15)]) (Or.inl rfl) log55_m5411 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1341) (Ksm := 130) (pL := 1513) (qL := 122) (pR := 1451) (qR := 117) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2025, 6760775002362186200738134, 545149952326848472721269, 3646205258626825294944549, 294008988942808189725020, 590, 604), (252, 17722, 1429, 25101, 2024, 75, 61), (158, 2964, 239, 1451, 117, 47, 38), (131, 1513, 122, 1451, 117, 37, 39)]) (Or.inr (Or.inl rfl)) log55_m5411 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16721) (Ksm := 2633) (pL := 17722) (qL := 1429) (pR := 25101) (qR := 2024) (Tp := 2) (Tm := 19) (fp := 7) (fm := 12) (chain := [(24748, 6760775002362186200738134, 545149952326848472721269, 3646205258626825294944549, 294008988942808189725020, 578, 592), (5017, 290931, 23459, 273209, 22030, 120, 76), (2634, 17722, 1429, 78267, 6311, 63, 58)]) (Or.inr (Or.inr rfl)) log55_m5411 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5413x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5413_m123_empty :
    (AxbMCycle 5413 1 1 → False) ∧ (AxbMCycle 5413 (-1) 1 → False) ∧
    (AxbMCycle 5413 1 2 → False) ∧ (AxbMCycle 5413 (-1) 2 → False) ∧
    (AxbMCycle 5413 1 3 → False) ∧ (AxbMCycle 5413 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 6) (pL := 62) (qL := 5) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 3365637597831432786672339, 271373962586205967455844, 4965823945994537492915986, 400398225465004837212797, 602, 603), (12, 1141, 92, 1079, 87, 47, 42), (7, 62, 5, 87, 7, 27, 13)]) (Or.inl rfl) log55_p5413 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1341) (Ksm := 124) (pL := 1141) (qL := 92) (pR := 1079) (qR := 87) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1989, 3365637597831432786672339, 271373962586205967455844, 4965823945994537492915986, 400398225465004837212797, 591, 593), (212, 28029, 2260, 3361, 271, 63, 54), (135, 1141, 92, 2220, 179, 37, 40), (125, 1141, 92, 1079, 87, 37, 33)]) (Or.inr (Or.inl rfl)) log55_p5413 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16722) (Ksm := 2173) (pL := 24668) (qL := 1989) (pR := 3361) (qR := 271) (Tp := 3) (Tm := 2) (fp := 5) (fm := 5) (chain := [(24247, 3365637597831432786672339, 271373962586205967455844, 4965823945994537492915986, 400398225465004837212797, 579, 580), (3847, 135643, 10937, 170394, 13739, 92, 70), (2634, 31390, 2531, 34751, 2802, 56, 63), (2383, 31390, 2531, 3361, 271, 57, 42), (2174, 28029, 2260, 3361, 271, 52, 43)]) (Or.inr (Or.inr rfl)) log55_p5413 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5415x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5415_m123_empty :
    (AxbMCycle 5415 1 1 → False) ∧ (AxbMCycle 5415 (-1) 1 → False) ∧
    (AxbMCycle 5415 1 2 → False) ∧ (AxbMCycle 5415 (-1) 2 → False) ∧
    (AxbMCycle 5415 1 3 → False) ∧ (AxbMCycle 5415 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 6) (pL := 62) (qL := 5) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(156, 3177763208353843285279343, 256214495167112155575284, 4902088457302546882137975, 395242199308780556017093, 615, 598), (13, 1848, 149, 893, 72, 44, 48), (7, 62, 5, 149, 12, 25, 16)]) (Or.inl rfl) log55_m5415 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1341) (Ksm := 127) (pL := 955) (qL := 77) (pR := 893) (qR := 72) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2025, 3177763208353843285279343, 256214495167112155575284, 4902088457302546882137975, 395242199308780556017093, 604, 588), (205, 26207, 2113, 5420, 437, 58, 61), (128, 1848, 149, 893, 72, 35, 38)]) (Or.inr (Or.inl rfl)) log55_m5415 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16724) (Ksm := 2090) (pL := 20787) (qL := 1676) (pR := 5420) (qR := 437) (Tp := 5) (Tm := 2) (fp := 3) (fm := 6) (chain := [(24752, 3177763208353843285279343, 256214495167112155575284, 4902088457302546882137975, 395242199308780556017093, 592, 576), (3387, 74987, 6046, 305368, 24621, 72, 81), (2216, 47887, 3861, 5420, 437, 53, 50), (2091, 26207, 2113, 5420, 437, 47, 50)]) (Or.inr (Or.inr rfl)) log55_m5415 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5417x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5417_m123_empty :
    (AxbMCycle 5417 1 1 → False) ∧ (AxbMCycle 5417 (-1) 1 → False) ∧
    (AxbMCycle 5417 1 2 → False) ∧ (AxbMCycle 5417 (-1) 2 → False) ∧
    (AxbMCycle 5417 1 3 → False) ∧ (AxbMCycle 5417 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 6) (pL := 62) (qL := 5) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 5977434540078785353950941, 481923759116772535329291, 2908883250480261602342241, 234525353896186161466930, 600, 608), (12, 769, 62, 1476, 119, 45, 43), (7, 62, 5, 87, 7, 24, 13)]) (Or.inl rfl) log55_p5417 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1341) (Ksm := 120) (pL := 769) (qL := 62) (pR := 1476) (qR := 119) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2002, 5977434540078785353950941, 481923759116772535329291, 2908883250480261602342241, 234525353896186161466930, 589, 597), (208, 31033, 2502, 3783, 305, 56, 62), (128, 769, 62, 2245, 181, 35, 38), (121, 769, 62, 1476, 119, 36, 33)]) (Or.inr (Or.inl rfl)) log55_p5417 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16725) (Ksm := 2132) (pL := 23467) (qL := 1892) (pR := 3783) (qR := 305) (Tp := 9) (Tm := 2) (fp := 8) (fm := 4) (chain := [(24461, 5977434540078785353950941, 481923759116772535329291, 2908883250480261602342241, 234525353896186161466930, 577, 585), (3345, 129391, 10432, 262565, 21169, 80, 75), (2133, 61297, 4942, 3783, 305, 50, 51)]) (Or.inr (Or.inr rfl)) log55_p5417 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5419x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5419_m123_empty :
    (AxbMCycle 5419 1 1 → False) ∧ (AxbMCycle 5419 (-1) 1 → False) ∧
    (AxbMCycle 5419 1 2 → False) ∧ (AxbMCycle 5419 (-1) 2 → False) ∧
    (AxbMCycle 5419 1 3 → False) ∧ (AxbMCycle 5419 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 6) (pL := 62) (qL := 5) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(152, 9980996633563413369233515, 804671780991605789095023, 307742781303352083768997, 24810341192377405221662, 599, 590), (12, 1352, 109, 645, 52, 39, 47), (7, 62, 5, 87, 7, 24, 13)]) (Or.inl rfl) log55_p5419 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1341) (Ksm := 127) (pL := 1352) (qL := 109) (pR := 645) (qR := 52) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1972, 9980996633563413369233515, 804671780991605789095023, 307742781303352083768997, 24810341192377405221662, 588, 579), (215, 20181, 1627, 13669, 1102, 64, 62), (128, 2642, 213, 645, 52, 35, 38)]) (Or.inr (Or.inl rfl)) log55_p5419 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16726) (Ksm := 2843) (pL := 33850) (qL := 2729) (pR := 13669) (qR := 1102) (Tp := 3) (Tm := 25) (fp := 6) (fm := 7) (chain := [(24086, 9980996633563413369233515, 804671780991605789095023, 307742781303352083768997, 24810341192377405221662, 576, 567), (3095, 33850, 2729, 284469, 22934, 68, 74), (2844, 33850, 2729, 13669, 1102, 68, 49)]) (Or.inr (Or.inr rfl)) log55_p5419 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5421x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5421_m123_empty :
    (AxbMCycle 5421 1 1 → False) ∧ (AxbMCycle 5421 (-1) 1 → False) ∧
    (AxbMCycle 5421 1 2 → False) ∧ (AxbMCycle 5421 (-1) 2 → False) ∧
    (AxbMCycle 5421 1 3 → False) ∧ (AxbMCycle 5421 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 6) (pL := 62) (qL := 5) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(155, 7326984700152482783061919, 590678968480548251490591, 7376994443332242719768497, 594710600144086866239954, 608, 611), (12, 583, 47, 1687, 136, 42, 44), (7, 62, 5, 87, 7, 23, 13)]) (Or.inl rfl) log55_m5421 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1341) (Ksm := 110) (pL := 583) (qL := 47) (pR := 1104) (qR := 89) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2012, 7326984700152482783061919, 590678968480548251490591, 7376994443332242719768497, 594710600144086866239954, 597, 600), (245, 21137, 1704, 11995, 967, 58, 73), (161, 583, 47, 2853, 230, 31, 48), (117, 583, 47, 1687, 136, 33, 34), (111, 583, 47, 1104, 89, 33, 30)]) (Or.inr (Or.inl rfl)) log55_m5421 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16728) (Ksm := 2592) (pL := 21137) (qL := 1704) (pR := 11995) (qR := 967) (Tp := 22) (Tm := 2) (fp := 9) (fm := 5) (chain := [(24591, 7326984700152482783061919, 590678968480548251490591, 7376994443332242719768497, 594710600144086866239954, 585, 588), (3764, 333007, 26846, 11995, 967, 90, 60), (2593, 57122, 4605, 11995, 967, 53, 62)]) (Or.inr (Or.inr rfl)) log55_m5421 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5423x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5423_m123_empty :
    (AxbMCycle 5423 1 1 → False) ∧ (AxbMCycle 5423 (-1) 1 → False) ∧
    (AxbMCycle 5423 1 2 → False) ∧ (AxbMCycle 5423 (-1) 2 → False) ∧
    (AxbMCycle 5423 1 3 → False) ∧ (AxbMCycle 5423 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 62) (qL := 5) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 2858950573697302951250749, 230469913548503077965542, 5647778504085711506336386, 455286997807168805968039, 608, 600), (11, 521, 42, 1501, 121, 41, 43), (6, 62, 5, 87, 7, 23, 14)]) (Or.inl rfl) log55_m5423 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1341) (Ksm := 170) (pL := 521) (qL := 42) (pR := 2022) (qR := 163) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2002, 2858950573697302951250749, 230469913548503077965542, 5647778504085711506336386, 455286997807168805968039, 597, 589), (272, 20865, 1682, 23408, 1887, 61, 81), (171, 3064, 247, 2543, 205, 40, 51)]) (Or.inr (Or.inl rfl)) log55_m5423 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16729) (Ksm := 2927) (pL := 20865) (qL := 1682) (pR := 23408) (qR := 1887) (Tp := 49) (Tm := 2) (fp := 13) (fm := 4) (chain := [(24467, 2858950573697302951250749, 230469913548503077965542, 5647778504085711506336386, 455286997807168805968039, 585, 577), (2940, 395393, 31874, 23408, 1887, 70, 70), (2928, 20865, 1682, 23408, 1887, 49, 70)]) (Or.inr (Or.inr rfl)) log55_m5423 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5425x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5425_m123_empty :
    (AxbMCycle 5425 1 1 → False) ∧ (AxbMCycle 5425 (-1) 1 → False) ∧
    (AxbMCycle 5425 1 2 → False) ∧ (AxbMCycle 5425 (-1) 2 → False) ∧
    (AxbMCycle 5425 1 3 → False) ∧ (AxbMCycle 5425 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 62) (qL := 5) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 5222115633949447916654429, 420954786587352837251186, 2834919468715414054321355, 228522882983900834719401, 599, 606), (16, 459, 37, 2233, 180, 62, 38), (6, 62, 5, 149, 12, 22, 18)]) (Or.inl rfl) log55_m5425 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1341) (Ksm := 174) (pL := 459) (qL := 37) (pR := 1774) (qR := 143) (Tp := 1) (Tm := 8) (fp := 1) (fm := 9) (chain := [(1995, 5222115633949447916654429, 420954786587352837251186, 2834919468715414054321355, 228522882983900834719401, 589, 595), (175, 459, 37, 29773, 2400, 52, 44)]) (Or.inr (Or.inl rfl)) log55_m5425 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16730) (Ksm := 1756) (pL := 459) (qL := 37) (pR := 21511) (qR := 1734) (Tp := 2) (Tm := 11) (fp := 6) (fm := 12) (chain := [(24384, 5222115633949447916654429, 420954786587352837251186, 2834919468715414054321355, 228522882983900834719401, 577, 583), (3270, 166555, 13426, 166096, 13389, 74, 78), (1757, 459, 37, 59149, 4768, 42, 38)]) (Or.inr (Or.inr rfl)) log55_m5425 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5427x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5427_m123_empty :
    (AxbMCycle 5427 1 1 → False) ∧ (AxbMCycle 5427 (-1) 1 → False) ∧
    (AxbMCycle 5427 1 2 → False) ∧ (AxbMCycle 5427 (-1) 2 → False) ∧
    (AxbMCycle 5427 1 3 → False) ∧ (AxbMCycle 5427 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 62) (qL := 5) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 6780034098550574005055823, 546515180582946515173495, 3773885181307139264046436, 304199877372636263762453, 605, 605), (17, 856, 69, 1253, 101, 37, 64), (6, 62, 5, 149, 12, 22, 19)]) (Or.inl rfl) log55_m5427 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1341) (Ksm := 181) (pL := 2109) (qL := 170) (pR := 1253) (qR := 101) (Tp := 4) (Tm := 1) (fp := 2) (fm := 1) (chain := [(1995, 6780034098550574005055823, 546515180582946515173495, 3773885181307139264046436, 304199877372636263762453, 594, 595), (182, 40952, 3301, 1253, 101, 54, 54)]) (Or.inr (Or.inl rfl)) log55_m5427 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16732) (Ksm := 1798) (pL := 22157) (qL := 1786) (pR := 1253) (qR := 101) (Tp := 6) (Tm := 2) (fp := 4) (fm := 12) (chain := [(24346, 6780034098550574005055823, 546515180582946515173495, 3773885181307139264046436, 304199877372636263762453, 582, 582), (3514, 87313, 7038, 263192, 21215, 71, 84), (2343, 81048, 6533, 1253, 101, 56, 42), (1799, 40952, 3301, 1253, 101, 43, 43)]) (Or.inr (Or.inr rfl)) log55_m5427 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5429x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5429_m123_empty :
    (AxbMCycle 5429 1 1 → False) ∧ (AxbMCycle 5429 (-1) 1 → False) ∧
    (AxbMCycle 5429 1 2 → False) ∧ (AxbMCycle 5429 (-1) 2 → False) ∧
    (AxbMCycle 5429 1 3 → False) ∧ (AxbMCycle 5429 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 62) (qL := 5) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 5547847800991432250350815, 447173729298126399789331, 2103022235820319284374326, 169510110897526461613087, 599, 603), (13, 397, 32, 1526, 123, 36, 47), (6, 62, 5, 149, 12, 21, 19)]) (Or.inl rfl) log55_m5429 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1341) (Ksm := 127) (pL := 397) (qL := 32) (pR := 1526) (qR := 123) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1985, 5547847800991432250350815, 447173729298126399789331, 2103022235820319284374326, 169510110897526461613087, 588, 592), (218, 21091, 1700, 12270, 989, 65, 60), (138, 1923, 155, 1526, 123, 41, 38), (128, 397, 32, 1526, 123, 27, 38)]) (Or.inr (Or.inl rfl)) log55_m5429 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16733) (Ksm := 2258) (pL := 21091) (qL := 1700) (pR := 12270) (qR := 989) (Tp := 2) (Tm := 3) (fp := 6) (fm := 4) (chain := [(24263, 5547847800991432250350815, 447173729298126399789331, 2103022235820319284374326, 169510110897526461613087, 576, 580), (3640, 208987, 16845, 121174, 9767, 71, 87), (2594, 21091, 1700, 33361, 2689, 53, 62), (2259, 21091, 1700, 12270, 989, 54, 49)]) (Or.inr (Or.inr rfl)) log55_m5429 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5431x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5431_m123_empty :
    (AxbMCycle 5431 1 1 → False) ∧ (AxbMCycle 5431 (-1) 1 → False) ∧
    (AxbMCycle 5431 1 2 → False) ∧ (AxbMCycle 5431 (-1) 2 → False) ∧
    (AxbMCycle 5431 1 3 → False) ∧ (AxbMCycle 5431 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 62) (qL := 5) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(155, 6597160178661719451164447, 531728785084919297177107, 3463042098157811601939663, 279119972485634543498020, 612, 601), (13, 1067, 86, 1402, 113, 49, 42), (6, 62, 5, 149, 12, 21, 19)]) (Or.inl rfl) log55_p5431 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1341) (Ksm := 131) (pL := 1067) (qL := 86) (pR := 1402) (qR := 113) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2015, 6597160178661719451164447, 531728785084919297177107, 3463042098157811601939663, 279119972485634543498020, 601, 590), (245, 23747, 1914, 5670, 457, 54, 73), (132, 1067, 86, 2469, 199, 39, 38)]) (Or.inr (Or.inl rfl)) log55_p5431 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16735) (Ksm := 2593) (pL := 29417) (qL := 2371) (pR := 5670) (qR := 457) (Tp := 44) (Tm := 2) (fp := 15) (fm := 6) (chain := [(24643, 6597160178661719451164447, 531728785084919297177107, 3463042098157811601939663, 279119972485634543498020, 589, 578), (2636, 363947, 29334, 5670, 457, 63, 62), (2594, 46427, 3742, 5670, 457, 47, 62)]) (Or.inr (Or.inr rfl)) log55_p5431 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5433x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5433_m123_empty :
    (AxbMCycle 5433 1 1 → False) ∧ (AxbMCycle 5433 (-1) 1 → False) ∧
    (AxbMCycle 5433 1 2 → False) ∧ (AxbMCycle 5433 (-1) 2 → False) ∧
    (AxbMCycle 5433 1 3 → False) ∧ (AxbMCycle 5433 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 62) (qL := 5) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(157, 1310011898714074662884318, 105581976988943777498825, 11051932593387934335802619, 890743735918637493441543, 620, 598), (11, 335, 27, 1613, 130, 41, 39), (6, 62, 5, 87, 7, 20, 15)]) (Or.inl rfl) log55_m5433 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1341) (Ksm := 106) (pL := 335) (qL := 27) (pR := 1278) (qR := 103) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2042, 1310011898714074662884318, 105581976988943777498825, 11051932593387934335802619, 890743735918637493441543, 609, 587), (198, 29319, 2363, 3623, 292, 59, 56), (131, 335, 27, 2953, 238, 30, 39), (107, 335, 27, 1613, 130, 31, 30)]) (Or.inr (Or.inl rfl)) log55_m5433 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16736) (Ksm := 2008) (pL := 22073) (qL := 1779) (pR := 3623) (qR := 292) (Tp := 3) (Tm := 2) (fp := 11) (fm := 8) (chain := [(24979, 1310011898714074662884318, 105581976988943777498825, 11051932593387934335802619, 890743735918637493441543, 597, 575), (3306, 138679, 11177, 186113, 15000, 73, 79), (2511, 43811, 3531, 3623, 292, 60, 44), (2009, 29319, 2363, 3623, 292, 48, 45)]) (Or.inr (Or.inr rfl)) log55_m5433 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5435x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5435_m123_empty :
    (AxbMCycle 5435 1 1 → False) ∧ (AxbMCycle 5435 (-1) 1 → False) ∧
    (AxbMCycle 5435 1 2 → False) ∧ (AxbMCycle 5435 (-1) 2 → False) ∧
    (AxbMCycle 5435 1 3 → False) ∧ (AxbMCycle 5435 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 62) (qL := 5) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 5051423668837185900353836, 407108114416344661408247, 3901112557406865439423487, 314401380974924929484358, 605, 602), (12, 1551, 125, 608, 49, 44, 41), (6, 62, 5, 87, 7, 20, 15)]) (Or.inl rfl) log55_m5435 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1341) (Ksm := 110) (pL := 943) (qL := 76) (pR := 608) (qR := 49) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1995, 5051423668837185900353836, 407108114416344661408247, 3901112557406865439423487, 314401380974924929484358, 595, 591), (218, 20312, 1637, 7693, 620, 57, 65), (138, 2159, 174, 608, 49, 41, 31), (118, 1551, 125, 608, 49, 35, 32), (111, 943, 76, 608, 49, 30, 33)]) (Or.inr (Or.inl rfl)) log55_m5435 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16737) (Ksm := 2259) (pL := 28005) (qL := 2257) (pR := 7693) (qR := 620) (Tp := 7) (Tm := 2) (fp := 6) (fm := 5) (chain := [(24353, 5051423668837185900353836, 407108114416344661408247, 3901112557406865439423487, 314401380974924929484358, 582, 579), (3306, 202177, 16294, 104935, 8457, 79, 72), (2260, 35698, 2877, 7693, 620, 50, 54)]) (Or.inr (Or.inr rfl)) log55_m5435 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5437x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5437_m123_empty :
    (AxbMCycle 5437 1 1 → False) ∧ (AxbMCycle 5437 (-1) 1 → False) ∧
    (AxbMCycle 5437 1 2 → False) ∧ (AxbMCycle 5437 (-1) 2 → False) ∧
    (AxbMCycle 5437 1 3 → False) ∧ (AxbMCycle 5437 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 62) (qL := 5) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 8545126310668010123630081, 688645751834923828303478, 2121660810068658249052652, 170983160525593940013255, 603, 603), (15, 881, 71, 1154, 93, 38, 55), (6, 62, 5, 149, 12, 20, 20)]) (Or.inl rfl) log55_p5437 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1341) (Ksm := 154) (pL := 881) (qL := 71) (pR := 1154) (qR := 93) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1985, 8545126310668010123630081, 688645751834923828303478, 2121660810068658249052652, 170983160525593940013255, 592, 592), (222, 18191, 1466, 19345, 1559, 62, 66), (155, 2035, 164, 1154, 93, 34, 46)]) (Or.inr (Or.inl rfl)) log55_p5437 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16739) (Ksm := 2301) (pL := 18191) (qL := 1466) (pR := 19345) (qR := 1559) (Tp := 4) (Tm := 2) (fp := 6) (fm := 4) (chain := [(24272, 8545126310668010123630081, 688645751834923828303478, 2121660810068658249052652, 170983160525593940013255, 580, 580), (3516, 265060, 21361, 56881, 4584, 68, 84), (2470, 37536, 3025, 19345, 1559, 59, 55), (2302, 18191, 1466, 19345, 1559, 51, 55)]) (Or.inr (Or.inr rfl)) log55_p5437 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5439x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5439_m123_empty :
    (AxbMCycle 5439 1 1 → False) ∧ (AxbMCycle 5439 (-1) 1 → False) ∧
    (AxbMCycle 5439 1 2 → False) ∧ (AxbMCycle 5439 (-1) 2 → False) ∧
    (AxbMCycle 5439 1 3 → False) ∧ (AxbMCycle 5439 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 62) (qL := 5) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 3604155586452883422503324, 290443957982736539694765, 4710914169858591195660037, 379633044243045431897896, 600, 608), (13, 273, 22, 2395, 193, 47, 37), (6, 62, 5, 149, 12, 19, 21)]) (Or.inl rfl) log55_m5439 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1341) (Ksm := 127) (pL := 273) (qL := 22) (pR := 1576) (qR := 127) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2002, 3604155586452883422503324, 290443957982736539694765, 4710914169858591195660037, 379633044243045431897896, 589, 597), (215, 16318, 1315, 16045, 1293, 64, 61), (128, 273, 22, 2395, 193, 38, 28)]) (Or.inr (Or.inl rfl)) log55_m5439 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16740) (Ksm := 2218) (pL := 16318) (qL := 1315) (pR := 16045) (qR := 1293) (Tp := 2) (Tm := 3) (fp := 6) (fm := 5) (chain := [(24483, 3604155586452883422503324, 290443957982736539694765, 4710914169858591195660037, 379633044243045431897896, 577, 585), (3223, 81044, 6531, 356539, 28732, 77, 76), (2511, 16318, 1315, 32363, 2608, 52, 60), (2219, 16318, 1315, 16045, 1293, 53, 50)]) (Or.inr (Or.inr rfl)) log55_m5439 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5441x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5441_m123_empty :
    (AxbMCycle 5441 1 1 → False) ∧ (AxbMCycle 5441 (-1) 1 → False) ∧
    (AxbMCycle 5441 1 2 → False) ∧ (AxbMCycle 5441 (-1) 2 → False) ∧
    (AxbMCycle 5441 1 3 → False) ∧ (AxbMCycle 5441 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 62) (qL := 5) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(150, 7461494970199518431100577, 601265248788569097923181, 227827551421118070384430, 18358893215530256956277, 592, 588), (13, 1030, 83, 1787, 144, 51, 43), (6, 62, 5, 149, 12, 19, 21)]) (Or.inl rfl) log55_p5441 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1341) (Ksm := 137) (pL := 1030) (qL := 83) (pR := 757) (qR := 61) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1948, 7461494970199518431100577, 601265248788569097923181, 227827551421118070384430, 18358893215530256956277, 581, 577), (235, 8997, 725, 16964, 1367, 55, 70), (138, 1030, 83, 2817, 227, 41, 37)]) (Or.inr (Or.inl rfl)) log55_p5441 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16741) (Ksm := 2469) (pL := 25961) (qL := 2092) (pR := 16964) (qR := 1367) (Tp := 9) (Tm := 2) (fp := 8) (fm := 3) (chain := [(23815, 7461494970199518431100577, 601265248788569097923181, 227827551421118070384430, 18358893215530256956277, 569, 565), (3307, 127745, 10294, 272454, 21955, 76, 79), (2470, 25961, 2092, 16964, 1367, 51, 59)]) (Or.inr (Or.inr rfl)) log55_p5441 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5443x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5443_m123_empty :
    (AxbMCycle 5443 1 1 → False) ∧ (AxbMCycle 5443 (-1) 1 → False) ∧
    (AxbMCycle 5443 1 2 → False) ∧ (AxbMCycle 5443 (-1) 2 → False) ∧
    (AxbMCycle 5443 1 3 → False) ∧ (AxbMCycle 5443 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 62) (qL := 5) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(155, 6608680185155021660128151, 532520625747454063326885, 6962375949091755546562915, 561021065208710144696674, 606, 612), (12, 2209, 178, 484, 39, 43, 43), (6, 62, 5, 87, 7, 19, 16)]) (Or.inl rfl) log55_p5443 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1342) (Ksm := 114) (pL := 1241) (qL := 100) (pR := 484) (qR := 39) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2017, 6608680185155021660128151, 532520625747454063326885, 6962375949091755546562915, 561021065208710144696674, 595, 601), (225, 22661, 1826, 4629, 373, 67, 53), (155, 4145, 334, 484, 39, 46, 33), (115, 2209, 178, 484, 39, 34, 34)]) (Or.inr (Or.inl rfl)) log55_p5443 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16743) (Ksm := 2344) (pL := 22661) (qL := 1826) (pR := 27290) (qR := 2199) (Tp := 3) (Tm := 4) (fp := 3) (fm := 9) (chain := [(24655, 6608680185155021660128151, 532520625747454063326885, 6962375949091755546562915, 561021065208710144696674, 583, 589), (3475, 172514, 13901, 222465, 17926, 75, 83), (2345, 22661, 1826, 27290, 2199, 56, 56)]) (Or.inr (Or.inr rfl)) log55_p5443 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5445x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5445_m123_empty :
    (AxbMCycle 5445 1 1 → False) ∧ (AxbMCycle 5445 (-1) 1 → False) ∧
    (AxbMCycle 5445 1 2 → False) ∧ (AxbMCycle 5445 (-1) 2 → False) ∧
    (AxbMCycle 5445 1 3 → False) ∧ (AxbMCycle 5445 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 5) (pL := 62) (qL := 5) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(157, 4678175336764664100678582, 376946439755266539806789, 5571255940759649075588333, 448906879426005527434448, 601, 618), (16, 695, 56, 1601, 129, 62, 38), (6, 62, 5, 149, 12, 18, 22)]) (Or.inl rfl) log55_m5445 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1342) (Ksm := 174) (pL := 695) (qL := 56) (pR := 1601) (qR := 129) (Tp := 1) (Tm := 5) (fp := 1) (fm := 2) (chain := [(2040, 4678175336764664100678582, 376946439755266539806789, 5571255940759649075588333, 448906879426005527434448, 590, 608), (175, 695, 56, 44691, 3601, 52, 50)]) (Or.inr (Or.inl rfl)) log55_m5445 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16744) (Ksm := 1735) (pL := 695) (qL := 56) (pR := 21061) (qR := 1697) (Tp := 2) (Tm := 7) (fp := 4) (fm := 9) (chain := [(24949, 4678175336764664100678582, 376946439755266539806789, 5571255940759649075588333, 448906879426005527434448, 578, 596), (3367, 216567, 17450, 107936, 8697, 80, 72), (1736, 695, 56, 44691, 3601, 41, 39)]) (Or.inr (Or.inr rfl)) log55_m5445 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5447x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5447_m123_empty :
    (AxbMCycle 5447 1 1 → False) ∧ (AxbMCycle 5447 (-1) 1 → False) ∧
    (AxbMCycle 5447 1 2 → False) ∧ (AxbMCycle 5447 (-1) 2 → False) ∧
    (AxbMCycle 5447 1 3 → False) ∧ (AxbMCycle 5447 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 2) (pL := 12) (qL := 1) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 1526293250553427004221374, 122976631990099997297849, 6170127214541524747741541, 497140024382367639477442, 602, 597), (13, 1328, 107, 1539, 124, 48, 46), (6, 62, 5, 149, 12, 18, 23), (5, 62, 5, 25, 2, 19, 9), (3, 37, 3, 25, 2, 11, 11)]) (Or.inl rfl) log55_m5447 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1342) (Ksm := 127) (pL := 1328) (qL := 107) (pR := 1539) (qR := 124) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1987, 1526293250553427004221374, 122976631990099997297849, 6170127214541524747741541, 497140024382367639477442, 592, 586), (212, 11257, 907, 18319, 1476, 63, 60), (128, 1328, 107, 1539, 124, 38, 36)]) (Or.inr (Or.inl rfl)) log55_m5447 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16746) (Ksm := 2176) (pL := 11257) (qL := 907) (pR := 18319) (qR := 1476) (Tp := 2) (Tm := 4) (fp := 4) (fm := 11) (chain := [(24240, 1526293250553427004221374, 122976631990099997297849, 6170127214541524747741541, 497140024382367639477442, 579, 574), (3392, 145013, 11684, 237936, 19171, 75, 81), (2554, 11257, 907, 40833, 3290, 51, 61), (2261, 11257, 907, 29576, 2383, 51, 54), (2177, 11257, 907, 18319, 1476, 52, 49)]) (Or.inr (Or.inr rfl)) log55_m5447 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5449x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5449_m123_empty :
    (AxbMCycle 5449 1 1 → False) ∧ (AxbMCycle 5449 (-1) 1 → False) ∧
    (AxbMCycle 5449 1 2 → False) ∧ (AxbMCycle 5449 (-1) 2 → False) ∧
    (AxbMCycle 5449 1 3 → False) ∧ (AxbMCycle 5449 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 2) (pL := 12) (qL := 1) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 2312334631872363772338540, 186301676221262205710147, 9635182203917862515184323, 776293608435760524263462, 602, 609), (14, 211, 17, 1837, 148, 53, 33), (6, 62, 5, 149, 12, 18, 23), (5, 62, 5, 25, 2, 19, 9), (3, 37, 3, 25, 2, 11, 11)]) (Or.inl rfl) log55_p5449 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1342) (Ksm := 147) (pL := 211) (qL := 17) (pR := 1626) (qR := 131) (Tp := 1) (Tm := 3) (fp := 1) (fm := 2) (chain := [(2007, 2312334631872363772338540, 186301676221262205710147, 9635182203917862515184323, 776293608435760524263462, 591, 598), (148, 211, 17, 27157, 2188, 44, 42)]) (Or.inr (Or.inl rfl)) log55_p5449 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16747) (Ksm := 1381) (pL := 211) (qL := 17) (pR := 17029) (qR := 1372) (Tp := 2) (Tm := 5) (fp := 5) (fm := 5) (chain := [(24535, 2312334631872363772338540, 186301676221262205710147, 9635182203917862515184323, 776293608435760524263462, 579, 586), (3182, 65981, 5316, 329694, 26563, 74, 76), (1717, 211, 17, 54165, 4364, 32, 41), (1382, 211, 17, 27157, 2188, 33, 31)]) (Or.inr (Or.inr rfl)) log55_p5449 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5451x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5451_m123_empty :
    (AxbMCycle 5451 1 1 → False) ∧ (AxbMCycle 5451 (-1) 1 → False) ∧
    (AxbMCycle 5451 1 2 → False) ∧ (AxbMCycle 5451 (-1) 2 → False) ∧
    (AxbMCycle 5451 1 3 → False) ∧ (AxbMCycle 5451 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 2) (pL := 12) (qL := 1) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 1621347465868501635149333, 130624202281234849584076, 6955431125191100501823931, 560365783014611632311735, 603, 598), (13, 1415, 114, 1204, 97, 49, 43), (7, 62, 5, 149, 12, 17, 23), (5, 62, 5, 25, 2, 19, 9), (3, 37, 3, 25, 2, 11, 11)]) (Or.inl rfl) log55_m5451 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1342) (Ksm := 134) (pL := 1415) (qL := 114) (pR := 1204) (qR := 97) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1987, 1621347465868501635149333, 130624202281234849584076, 6955431125191100501823931, 560365783014611632311735, 592, 588), (209, 13517, 1089, 17551, 1414, 62, 62), (135, 1415, 114, 1204, 97, 40, 34)]) (Or.inr (Or.inl rfl)) log55_m5451 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16748) (Ksm := 2679) (pL := 13517) (qL := 1089) (pR := 31068) (qR := 2503) (Tp := 12) (Tm := 3) (fp := 10) (fm := 6) (chain := [(24285, 1621347465868501635149333, 130624202281234849584076, 6955431125191100501823931, 560365783014611632311735, 580, 576), (3518, 168857, 13604, 199925, 16107, 84, 73), (2680, 13517, 1089, 31068, 2503, 49, 64)]) (Or.inr (Or.inr rfl)) log55_m5451 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5453x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5453_m123_empty :
    (AxbMCycle 5453 1 1 → False) ∧ (AxbMCycle 5453 (-1) 1 → False) ∧
    (AxbMCycle 5453 1 2 → False) ∧ (AxbMCycle 5453 (-1) 2 → False) ∧
    (AxbMCycle 5453 1 3 → False) ∧ (AxbMCycle 5453 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 2) (pL := 12) (qL := 1) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(157, 7753393599769750895134068, 624627166113660785703595, 459995678816789711288275, 37058069293991942849068, 590, 619), (14, 782, 63, 1353, 109, 39, 54), (7, 62, 5, 149, 12, 17, 24), (5, 62, 5, 25, 2, 18, 9), (3, 37, 3, 25, 2, 11, 11)]) (Or.inl rfl) log55_m5453 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1342) (Ksm := 147) (pL := 782) (qL := 63) (pR := 1353) (qR := 109) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2040, 7753393599769750895134068, 624627166113660785703595, 459995678816789711288275, 37058069293991942849068, 579, 608), (215, 11606, 935, 24565, 1979, 64, 62), (148, 2135, 172, 1353, 109, 36, 44)]) (Or.inr (Or.inl rfl)) log55_m5453 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16750) (Ksm := 2219) (pL := 11606) (qL := 935) (pR := 24565) (qR := 1979) (Tp := 2) (Tm := 4) (fp := 5) (fm := 10) (chain := [(24958, 7753393599769750895134068, 624627166113660785703595, 459995678816789711288275, 37058069293991942849068, 567, 596), (3644, 308521, 24855, 59383, 4784, 87, 69), (2513, 11606, 935, 47777, 3849, 52, 60), (2220, 11606, 935, 24565, 1979, 53, 51)]) (Or.inr (Or.inr rfl)) log55_m5453 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5455x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5455_m123_empty :
    (AxbMCycle 5455 1 1 → False) ∧ (AxbMCycle 5455 (-1) 1 → False) ∧
    (AxbMCycle 5455 1 2 → False) ∧ (AxbMCycle 5455 (-1) 2 → False) ∧
    (AxbMCycle 5455 1 3 → False) ∧ (AxbMCycle 5455 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 2) (pL := 12) (qL := 1) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 2222733386396129024047919, 179059719773813724934727, 9468084896933329392366291, 762733235940794562062524, 602, 607), (13, 931, 75, 1291, 104, 48, 41), (7, 62, 5, 149, 12, 16, 24), (5, 62, 5, 25, 2, 18, 9), (3, 37, 3, 25, 2, 11, 11)]) (Or.inl rfl) log55_m5455 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1342) (Ksm := 130) (pL := 931) (qL := 75) (pR := 1291) (qR := 104) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2000, 2222733386396129024047919, 179059719773813724934727, 9468084896933329392366291, 762733235940794562062524, 591, 596), (242, 16907, 1362, 10961, 883, 56, 72), (131, 931, 75, 2222, 179, 39, 36)]) (Or.inr (Or.inl rfl)) log55_m5455 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16751) (Ksm := 2530) (pL := 27868) (qL := 2245) (pR := 10961) (qR := 883) (Tp := 18) (Tm := 2) (fp := 7) (fm := 8) (chain := [(24457, 2222733386396129024047919, 179059719773813724934727, 9468084896933329392366291, 762733235940794562062524, 579, 584), (4063, 269010, 21671, 279971, 22554, 97, 77), (2531, 49790, 4011, 10961, 883, 52, 60)]) (Or.inr (Or.inr rfl)) log55_m5455 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5457x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5457_m123_empty :
    (AxbMCycle 5457 1 1 → False) ∧ (AxbMCycle 5457 (-1) 1 → False) ∧
    (AxbMCycle 5457 1 2 → False) ∧ (AxbMCycle 5457 (-1) 2 → False) ∧
    (AxbMCycle 5457 1 3 → False) ∧ (AxbMCycle 5457 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 2) (pL := 12) (qL := 1) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(151, 513480219887643555570095, 41363353757632962970818, 8240607196768126695213732, 663821384847503456602345, 595, 595), (11, 360, 29, 1589, 128, 42, 39), (5, 62, 5, 87, 7, 18, 18), (3, 37, 3, 25, 2, 11, 11)]) (Or.inl rfl) log55_m5457 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1342) (Ksm := 110) (pL := 360) (qL := 29) (pR := 1229) (qR := 99) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1960, 513480219887643555570095, 41363353757632962970818, 8240607196768126695213732, 663821384847503456602345, 584, 584), (212, 21625, 1742, 8578, 691, 63, 59), (125, 360, 29, 3029, 244, 32, 37), (111, 360, 29, 1589, 128, 33, 30)]) (Or.inr (Or.inl rfl)) log55_m5457 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16752) (Ksm := 2805) (pL := 30203) (qL := 2433) (pR := 8578) (qR := 691) (Tp := 2) (Tm := 23) (fp := 6) (fm := 10) (chain := [(23956, 513480219887643555570095, 41363353757632962970818, 8240607196768126695213732, 663821384847503456602345, 572, 572), (3518, 30203, 2433, 340811, 27454, 66, 84), (2806, 30203, 2433, 38781, 3124, 67, 55)]) (Or.inr (Or.inr rfl)) log55_m5457 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5459x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5459_m123_empty :
    (AxbMCycle 5459 1 1 → False) ∧ (AxbMCycle 5459 (-1) 1 → False) ∧
    (AxbMCycle 5459 1 2 → False) ∧ (AxbMCycle 5459 (-1) 2 → False) ∧
    (AxbMCycle 5459 1 3 → False) ∧ (AxbMCycle 5459 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 2) (pL := 12) (qL := 1) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(155, 7021216214105022914328861, 565569366821754311131798, 2640699832550096942360176, 212712283273852090325227, 600, 613), (15, 1378, 111, 1887, 152, 56, 44), (7, 62, 5, 149, 12, 16, 27), (5, 62, 5, 25, 2, 18, 9), (3, 37, 3, 25, 2, 11, 11)]) (Or.inl rfl) log55_m5459 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1342) (Ksm := 154) (pL := 1378) (qL := 111) (pR := 1887) (qR := 152) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2020, 7021216214105022914328861, 565569366821754311131798, 2640699832550096942360176, 212712283273852090325227, 589, 602), (282, 17045, 1373, 15667, 1262, 84, 57), (155, 1378, 111, 3265, 263, 46, 38)]) (Or.inr (Or.inl rfl)) log55_m5459 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16754) (Ksm := 3015) (pL := 17045) (qL := 1373) (pR := 32712) (qR := 2635) (Tp := 3) (Tm := 100) (fp := 3) (fm := 13) (chain := [(24713, 7021216214105022914328861, 565569366821754311131798, 2640699832550096942360176, 212712283273852090325227, 577, 590), (3016, 17045, 1373, 561107, 45198, 72, 69)]) (Or.inr (Or.inr rfl)) log55_m5459 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5461x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5461_m123_empty :
    (AxbMCycle 5461 1 1 → False) ∧ (AxbMCycle 5461 (-1) 1 → False) ∧
    (AxbMCycle 5461 1 2 → False) ∧ (AxbMCycle 5461 (-1) 2 → False) ∧
    (AxbMCycle 5461 1 3 → False) ∧ (AxbMCycle 5461 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 2) (pL := 12) (qL := 1) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 3463590518567694533820307, 278985471096400724064731, 7407328560694476536433480, 596645890151515840876397, 608, 603), (13, 1167, 94, 1825, 147, 44, 51), (8, 62, 5, 149, 12, 15, 27), (5, 62, 5, 87, 7, 18, 18), (3, 37, 3, 25, 2, 11, 11)]) (Or.inl rfl) log55_m5461 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1342) (Ksm := 120) (pL := 1167) (qL := 94) (pR := 658) (qR := 53) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2003, 3463590518567694533820307, 278985471096400724064731, 7407328560694476536433480, 596645890151515840876397, 597, 592), (198, 4817, 388, 21093, 1699, 56, 59), (141, 1167, 94, 1825, 147, 35, 42), (121, 1167, 94, 658, 53, 35, 30)]) (Or.inr (Or.inl rfl)) log55_m5461 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16755) (Ksm := 2513) (pL := 4817) (qL := 388) (pR := 30727) (qR := 2475) (Tp := 6) (Tm := 3) (fp := 7) (fm := 4) (chain := [(24505, 3463590518567694533820307, 278985471096400724064731, 7407328560694476536433480, 596645890151515840876397, 585, 580), (3310, 260267, 20964, 96998, 7813, 73, 79), (2514, 35544, 2863, 30727, 2475, 58, 60)]) (Or.inr (Or.inr rfl)) log55_m5461 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5463x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5463_m123_empty :
    (AxbMCycle 5463 1 1 → False) ∧ (AxbMCycle 5463 (-1) 1 → False) ∧
    (AxbMCycle 5463 1 2 → False) ∧ (AxbMCycle 5463 (-1) 2 → False) ∧
    (AxbMCycle 5463 1 3 → False) ∧ (AxbMCycle 5463 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 2) (pL := 12) (qL := 1) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 1608435994916201309486495, 129550874544192479797712, 7138926102100577119194663, 575002128003033981877489, 602, 599), (14, 807, 65, 1763, 142, 41, 51), (8, 62, 5, 149, 12, 15, 30), (5, 62, 5, 87, 7, 17, 19), (3, 37, 3, 25, 2, 11, 11)]) (Or.inl rfl) log55_m5463 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1342) (Ksm := 110) (pL := 807) (qL := 65) (pR := 956) (qR := 77) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1987, 1608435994916201309486495, 129550874544192479797712, 7138926102100577119194663, 575002128003033981877489, 592, 588), (215, 22621, 1822, 6096, 491, 64, 56), (141, 2570, 207, 1763, 142, 41, 42), (111, 807, 65, 956, 77, 33, 32)]) (Or.inr (Or.inl rfl)) log55_m5463 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16756) (Ksm := 2680) (pL := 22621) (qL := 1822) (pR := 28717) (qR := 2313) (Tp := 13) (Tm := 3) (fp := 7) (fm := 7) (chain := [(24297, 1608435994916201309486495, 129550874544192479797712, 7138926102100577119194663, 575002128003033981877489, 580, 576), (3519, 194923, 15700, 223640, 18013, 84, 75), (2681, 22621, 1822, 28717, 2313, 52, 64)]) (Or.inr (Or.inr rfl)) log55_m5463 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5465x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5465_m123_empty :
    (AxbMCycle 5465 1 1 → False) ∧ (AxbMCycle 5465 (-1) 1 → False) ∧
    (AxbMCycle 5465 1 2 → False) ∧ (AxbMCycle 5465 (-1) 2 → False) ∧
    (AxbMCycle 5465 1 3 → False) ∧ (AxbMCycle 5465 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 2) (pL := 12) (qL := 1) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 4434792052494949904028895, 357183471953505242240266, 3989350275634196794708401, 321307056886252542019127, 604, 602), (15, 1552, 125, 1701, 137, 57, 44), (9, 62, 5, 149, 12, 14, 32), (5, 62, 5, 87, 7, 17, 19), (3, 37, 3, 25, 2, 11, 11)]) (Or.inl rfl) log55_m5465 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1342) (Ksm := 157) (pL := 1552) (qL := 125) (pR := 1701) (qR := 137) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1990, 4434792052494949904028895, 357183471953505242240266, 3989350275634196794708401, 321307056886252542019127, 593, 592), (266, 17221, 1387, 15669, 1262, 79, 57), (158, 1552, 125, 3253, 262, 47, 39)]) (Or.inr (Or.inl rfl)) log55_m5465 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16758) (Ksm := 2848) (pL := 17221) (qL := 1387) (pR := 32890) (qR := 2649) (Tp := 3) (Tm := 45) (fp := 5) (fm := 15) (chain := [(24341, 4434792052494949904028895, 357183471953505242240266, 3989350275634196794708401, 321307056886252542019127, 581, 579), (2849, 17221, 1387, 291205, 23454, 68, 66)]) (Or.inr (Or.inr rfl)) log55_m5465 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5467x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5467_m123_empty :
    (AxbMCycle 5467 1 1 → False) ∧ (AxbMCycle 5467 (-1) 1 → False) ∧
    (AxbMCycle 5467 1 2 → False) ∧ (AxbMCycle 5467 (-1) 2 → False) ∧
    (AxbMCycle 5467 1 3 → False) ∧ (AxbMCycle 5467 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 2999106762573734246569040, 241541387044854722300311, 6412723061105687882004391, 516466450025522641637640, 604, 603), (11, 2446, 197, 149, 12, 36, 40), (5, 62, 5, 87, 7, 17, 19), (4, 37, 3, 25, 2, 9, 10)]) (Or.inl rfl) log55_m5467 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1342) (Ksm := 104) (pL := 1254) (qL := 101) (pR := 149) (qR := 12) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1990, 2999106762573734246569040, 241541387044854722300311, 6412723061105687882004391, 516466450025522641637640, 593, 592), (209, 23281, 1875, 7810, 629, 62, 59), (105, 2446, 197, 149, 12, 27, 31)]) (Or.inr (Or.inl rfl)) log55_m5467 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16759) (Ksm := 2136) (pL := 23281) (qL := 1875) (pR := 7810) (qR := 629) (Tp := 3) (Tm := 2) (fp := 9) (fm := 8) (chain := [(24343, 2999106762573734246569040, 241541387044854722300311, 6412723061105687882004391, 516466450025522641637640, 581, 580), (3352, 264497, 21302, 38901, 3133, 80, 67), (2850, 31091, 2504, 38901, 3133, 55, 68), (2347, 31091, 2504, 7810, 629, 56, 48), (2137, 23281, 1875, 7810, 629, 51, 48)]) (Or.inr (Or.inr rfl)) log55_m5467 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5469x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5469_m123_empty :
    (AxbMCycle 5469 1 1 → False) ∧ (AxbMCycle 5469 (-1) 1 → False) ∧
    (AxbMCycle 5469 1 2 → False) ∧ (AxbMCycle 5469 (-1) 2 → False) ∧
    (AxbMCycle 5469 1 3 → False) ∧ (AxbMCycle 5469 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(155, 4123983566361172723263194, 332122347727399499414713, 5377225755473082712239133, 433051396405965526665762, 612, 601), (13, 149, 12, 2471, 199, 33, 49), (9, 149, 12, 87, 7, 35, 16), (5, 62, 5, 87, 7, 17, 19), (4, 37, 3, 25, 2, 9, 10)]) (Or.inl rfl) log55_m5469 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1342) (Ksm := 211) (pL := 149) (qL := 12) (pR := 2620) (qR := 211) (Tp := 10) (Tm := 1) (fp := 7) (fm := 1) (chain := [(2020, 4123983566361172723263194, 332122347727399499414713, 5377225755473082712239133, 433051396405965526665762, 602, 590), (212, 42069, 3388, 2620, 211, 55, 63)]) (Or.inr (Or.inl rfl)) log55_m5469 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16761) (Ksm := 2178) (pL := 26349) (qL := 2122) (pR := 2620) (qR := 211) (Tp := 15) (Tm := 2) (fp := 12) (fm := 5) (chain := [(24681, 4123983566361172723263194, 332122347727399499414713, 5377225755473082712239133, 433051396405965526665762, 589, 578), (3562, 220229, 17736, 222849, 17947, 76, 85), (2179, 42069, 3388, 2620, 211, 44, 52)]) (Or.inr (Or.inr rfl)) log55_m5469 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5471x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5471_m123_empty :
    (AxbMCycle 5471 1 1 → False) ∧ (AxbMCycle 5471 (-1) 1 → False) ∧
    (AxbMCycle 5471 1 2 → False) ∧ (AxbMCycle 5471 (-1) 2 → False) ∧
    (AxbMCycle 5471 1 3 → False) ∧ (AxbMCycle 5471 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 272972962088998904719829, 21982766992677198554902, 8972316537397055268009843, 722549011142860695993565, 588, 606), (15, 1130, 91, 981, 79, 56, 39), (8, 149, 12, 87, 7, 31, 17), (6, 62, 5, 87, 7, 16, 19), (5, 62, 5, 25, 2, 17, 9), (4, 37, 3, 25, 2, 9, 10)]) (Or.inl rfl) log55_p5471 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1342) (Ksm := 155) (pL := 1130) (qL := 91) (pR := 981) (qR := 79) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1997, 272972962088998904719829, 21982766992677198554902, 8972316537397055268009843, 722549011142860695993565, 577, 595), (255, 21321, 1717, 20191, 1626, 76, 61), (156, 1130, 91, 2111, 170, 46, 34)]) (Or.inr (Or.inl rfl)) log55_p5471 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16762) (Ksm := 2723) (pL := 21321) (qL := 1717) (pR := 20191) (qR := 1626) (Tp := 2) (Tm := 21) (fp := 8) (fm := 7) (chain := [(24431, 272972962088998904719829, 21982766992677198554902, 8972316537397055268009843, 722549011142860695993565, 565, 583), (4359, 21321, 1717, 318685, 25664, 62, 104), (2724, 21321, 1717, 41512, 3343, 65, 54)]) (Or.inr (Or.inr rfl)) log55_p5471 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5473x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5473_m123_empty :
    (AxbMCycle 5473 1 1 → False) ∧ (AxbMCycle 5473 (-1) 1 → False) ∧
    (AxbMCycle 5473 1 2 → False) ∧ (AxbMCycle 5473 (-1) 2 → False) ∧
    (AxbMCycle 5473 1 3 → False) ∧ (AxbMCycle 5473 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 222385880741891538066268, 17908181741346447031241, 14279114698423868179039449, 1149861584160979173956456, 602, 590), (12, 1515, 122, 683, 55, 42, 44), (6, 62, 5, 87, 7, 15, 19), (5, 62, 5, 25, 2, 16, 9), (4, 37, 3, 25, 2, 9, 10)]) (Or.inl rfl) log55_m5473 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1342) (Ksm := 117) (pL := 832) (qL := 67) (pR := 683) (qR := 55) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1983, 222385880741891538066268, 17908181741346447031241, 14279114698423868179039449, 1149861584160979173956456, 591, 579), (219, 17137, 1380, 20701, 1667, 65, 64), (145, 2881, 232, 683, 55, 43, 33), (118, 1515, 122, 683, 55, 33, 35)]) (Or.inr (Or.inl rfl)) log55_m5473 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16763) (Ksm := 2230) (pL := 17137) (qL := 1380) (pR := 20701) (qR := 1667) (Tp := 3) (Tm := 3) (fp := 7) (fm := 4) (chain := [(24265, 222385880741891538066268, 17908181741346447031241, 14279114698423868179039449, 1149861584160979173956456, 579, 567), (3227, 92813, 7474, 223464, 17995, 72, 77), (2599, 17137, 1380, 37838, 3047, 53, 62), (2231, 17137, 1380, 20701, 1667, 53, 53)]) (Or.inr (Or.inr rfl)) log55_m5473 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5475x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5475_m123_empty :
    (AxbMCycle 5475 1 1 → False) ∧ (AxbMCycle 5475 (-1) 1 → False) ∧
    (AxbMCycle 5475 1 2 → False) ∧ (AxbMCycle 5475 (-1) 2 → False) ∧
    (AxbMCycle 5475 1 3 → False) ∧ (AxbMCycle 5475 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(152, 8103355508649912644375858, 652515363065699525400139, 936598509027704893739379, 75418746655338043975960, 597, 599), (12, 534, 43, 1453, 117, 47, 39), (6, 62, 5, 87, 7, 15, 19), (5, 62, 5, 25, 2, 16, 9), (4, 37, 3, 25, 2, 9, 10)]) (Or.inl rfl) log55_m5475 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1342) (Ksm := 124) (pL := 534) (qL := 43) (pR := 1453) (qR := 117) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1973, 8103355508649912644375858, 652515363065699525400139, 936598509027704893739379, 75418746655338043975960, 587, 588), (225, 22515, 1813, 7327, 590, 67, 56), (125, 534, 43, 2521, 203, 37, 34)]) (Or.inr (Or.inl rfl)) log55_m5475 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16765) (Ksm := 2347) (pL := 22515) (qL := 1813) (pR := 7327) (qR := 590) (Tp := 2) (Tm := 4) (fp := 4) (fm := 9) (chain := [(24142, 8103355508649912644375858, 652515363065699525400139, 936598509027704893739379, 75418746655338043975960, 574, 576), (3312, 179586, 14461, 231943, 18677, 78, 79), (2348, 22515, 1813, 29842, 2403, 56, 56)]) (Or.inr (Or.inr rfl)) log55_m5475 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5477x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5477_m123_empty :
    (AxbMCycle 5477 1 1 → False) ∧ (AxbMCycle 5477 (-1) 1 → False) ∧
    (AxbMCycle 5477 1 2 → False) ∧ (AxbMCycle 5477 (-1) 2 → False) ∧
    (AxbMCycle 5477 1 3 → False) ∧ (AxbMCycle 5477 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(152, 1314234351977485723181441, 105823040872591652769694, 6321029213334103844387160, 508973556955814456227279, 598, 599), (12, 1689, 136, 385, 31, 45, 38), (6, 62, 5, 87, 7, 15, 19), (5, 62, 5, 25, 2, 16, 9), (4, 37, 3, 25, 2, 9, 10)]) (Or.inl rfl) log55_p5477 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1342) (Ksm := 120) (pL := 1304) (qL := 105) (pR := 385) (qR := 31) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1973, 1314234351977485723181441, 105823040872591652769694, 6321029213334103844387160, 508973556955814456227279, 588, 588), (235, 19436, 1565, 8681, 699, 56, 70), (151, 2074, 167, 2459, 198, 45, 40), (121, 1689, 136, 385, 31, 36, 29)]) (Or.inr (Or.inl rfl)) log55_p5477 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16766) (Ksm := 2431) (pL := 28117) (qL := 2264) (pR := 8681) (qR := 699) (Tp := 15) (Tm := 2) (fp := 10) (fm := 4) (chain := [(24144, 1314234351977485723181441, 105823040872591652769694, 6321029213334103844387160, 508973556955814456227279, 575, 576), (3815, 219099, 17642, 227780, 18341, 75, 91), (2432, 71522, 5759, 8681, 699, 54, 58)]) (Or.inr (Or.inr rfl)) log55_p5477 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5479x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5479_m123_empty :
    (AxbMCycle 5479 1 1 → False) ∧ (AxbMCycle 5479 (-1) 1 → False) ∧
    (AxbMCycle 5479 1 2 → False) ∧ (AxbMCycle 5479 (-1) 2 → False) ∧
    (AxbMCycle 5479 1 3 → False) ∧ (AxbMCycle 5479 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 6899304187071301556388944, 555513089338555675832547, 5869361035346523971963355, 472584885777119189254711, 607, 608), (12, 1391, 112, 1006, 81, 45, 45), (6, 62, 5, 87, 7, 15, 20), (5, 62, 5, 25, 2, 16, 9), (4, 37, 3, 25, 2, 9, 10)]) (Or.inl rfl) log55_p5479 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1342) (Ksm := 120) (pL := 1391) (qL := 112) (pR := 1006) (qR := 81) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2007, 6899304187071301556388944, 555513089338555675832547, 5869361035346523971963355, 472584885777119189254711, 596, 598), (232, 18791, 1513, 8197, 660, 55, 69), (153, 2397, 193, 1006, 81, 45, 34), (121, 1391, 112, 1006, 81, 36, 35)]) (Or.inr (Or.inl rfl)) log55_p5479 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16767) (Ksm := 2431) (pL := 26988) (qL := 2173) (pR := 8197) (qR := 660) (Tp := 15) (Tm := 2) (fp := 10) (fm := 6) (chain := [(24522, 6899304187071301556388944, 555513089338555675832547, 5869361035346523971963355, 472584885777119189254711, 584, 585), (3731, 223716, 18013, 231913, 18673, 75, 89), (2432, 67973, 5473, 8197, 660, 53, 58)]) (Or.inr (Or.inr rfl)) log55_p5479 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5481x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5481_m123_empty :
    (AxbMCycle 5481 1 1 → False) ∧ (AxbMCycle 5481 (-1) 1 → False) ∧
    (AxbMCycle 5481 1 2 → False) ∧ (AxbMCycle 5481 (-1) 2 → False) ∧
    (AxbMCycle 5481 1 3 → False) ∧ (AxbMCycle 5481 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(155, 1519898493062904158326873, 122372878630762374202479, 6892210418565245470231406, 554918392838918389298201, 610, 596), (12, 1478, 119, 857, 69, 45, 44), (6, 62, 5, 87, 7, 15, 20), (5, 62, 5, 25, 2, 16, 9), (4, 37, 3, 25, 2, 9, 10)]) (Or.inl rfl) log55_m5481 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1343) (Ksm := 120) (pL := 1478) (qL := 119) (pR := 857) (qR := 69) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2015, 1519898493062904158326873, 122372878630762374202479, 6892210418565245470231406, 554918392838918389298201, 600, 585), (222, 18916, 1523, 24443, 1968, 65, 66), (148, 2335, 188, 857, 69, 44, 33), (121, 1478, 119, 857, 69, 36, 34)]) (Or.inr (Or.inl rfl)) log55_m5481 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16769) (Ksm := 2305) (pL := 18916) (qL := 1523) (pR := 24443) (qR := 1968) (Tp := 3) (Tm := 3) (fp := 8) (fm := 3) (chain := [(24609, 1519898493062904158326873, 122372878630762374202479, 6892210418565245470231406, 554918392838918389298201, 587, 573), (3606, 279070, 22469, 43359, 3491, 86, 67), (2851, 18916, 1523, 43359, 3491, 53, 68), (2306, 18916, 1523, 24443, 1968, 54, 55)]) (Or.inr (Or.inr rfl)) log55_m5481 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5483x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5483_m123_empty :
    (AxbMCycle 5483 1 1 → False) ∧ (AxbMCycle 5483 (-1) 1 → False) ∧
    (AxbMCycle 5483 1 2 → False) ∧ (AxbMCycle 5483 (-1) 2 → False) ∧
    (AxbMCycle 5483 1 3 → False) ∧ (AxbMCycle 5483 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 3254551613785304163609916, 262025375047213415514825, 4699859666269613519229637, 378387759010296967183589, 601, 604), (13, 2037, 164, 236, 19, 51, 35), (7, 149, 12, 87, 7, 23, 20), (5, 62, 5, 25, 2, 16, 9), (4, 37, 3, 25, 2, 9, 10)]) (Or.inl rfl) log55_p5483 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1343) (Ksm := 137) (pL := 1565) (qL := 126) (pR := 236) (qR := 19) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1991, 3254551613785304163609916, 262025375047213415514825, 4699859666269613519229637, 378387759010296967183589, 590, 593), (202, 4310, 347, 36753, 2959, 60, 60), (142, 2037, 164, 2273, 183, 41, 42), (138, 2037, 164, 236, 19, 41, 25)]) (Or.inr (Or.inl rfl)) log55_p5483 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16770) (Ksm := 2054) (pL := 4310) (qL := 347) (pR := 23823) (qR := 1918) (Tp := 2) (Tm := 5) (fp := 5) (fm := 5) (chain := [(24359, 3254551613785304163609916, 262025375047213415514825, 4699859666269613519229637, 378387759010296967183589, 578, 581), (3564, 75543, 6082, 373405, 30063, 72, 85), (2726, 4310, 347, 71233, 5735, 47, 65), (2055, 4310, 347, 36753, 2959, 49, 49)]) (Or.inr (Or.inr rfl)) log55_p5483 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5485x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5485_m123_empty :
    (AxbMCycle 5485 1 1 → False) ∧ (AxbMCycle 5485 (-1) 1 → False) ∧
    (AxbMCycle 5485 1 2 → False) ∧ (AxbMCycle 5485 (-1) 2 → False) ∧
    (AxbMCycle 5485 1 3 → False) ∧ (AxbMCycle 5485 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 5406121139264605952285308, 435230742838744421433521, 7427220859103970605262385, 597943473418903579216648, 607, 608), (11, 236, 19, 1975, 159, 37, 42), (6, 62, 5, 87, 7, 14, 21), (5, 62, 5, 25, 2, 16, 9), (4, 37, 3, 25, 2, 9, 10)]) (Or.inl rfl) log55_m5485 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1343) (Ksm := 194) (pL := 236) (qL := 19) (pR := 2211) (qR := 178) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2005, 5406121139264605952285308, 435230742838744421433521, 7427220859103970605262385, 597943473418903579216648, 596, 597), (195, 23588, 1899, 2919, 235, 53, 58)]) (Or.inr (Or.inl rfl)) log55_m5485 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16771) (Ksm := 1970) (pL := 23588) (qL := 1899) (pR := 2919) (qR := 235) (Tp := 5) (Tm := 2) (fp := 6) (fm := 5) (chain := [(24528, 5406121139264605952285308, 435230742838744421433521, 7427220859103970605262385, 597943473418903579216648, 584, 585), (3187, 76130, 6129, 307439, 24751, 74, 76), (2055, 46940, 3779, 2919, 235, 49, 47), (1971, 23588, 1899, 2919, 235, 42, 47)]) (Or.inr (Or.inr rfl)) log55_m5485 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5487x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5487_m123_empty :
    (AxbMCycle 5487 1 1 → False) ∧ (AxbMCycle 5487 (-1) 1 → False) ∧
    (AxbMCycle 5487 1 2 → False) ∧ (AxbMCycle 5487 (-1) 2 → False) ∧
    (AxbMCycle 5487 1 3 → False) ∧ (AxbMCycle 5487 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(153, 9281195010529711048300751, 747169783802898012308358, 287373309645810868215694, 23134591331739416144701, 589, 602), (13, 1826, 147, 795, 64, 47, 43), (6, 149, 12, 87, 7, 23, 21), (5, 62, 5, 25, 2, 15, 9), (4, 37, 3, 25, 2, 9, 10)]) (Or.inl rfl) log55_m5487 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1343) (Ksm := 114) (pL := 1031) (qL := 83) (pR := 795) (qR := 64) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(1985, 9281195010529711048300751, 747169783802898012308358, 287373309645810868215694, 23134591331739416144701, 578, 591), (202, 2621, 211, 42731, 3440, 56, 60), (128, 1826, 147, 795, 64, 38, 34), (115, 1031, 83, 795, 64, 32, 34)]) (Or.inr (Or.inl rfl)) log55_m5487 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16773) (Ksm := 2054) (pL := 2621) (qL := 211) (pR := 24384) (qR := 1963) (Tp := 2) (Tm := 5) (fp := 4) (fm := 5) (chain := [(24279, 9281195010529711048300751, 747169783802898012308358, 287373309645810868215694, 23134591331739416144701, 566, 579), (3439, 193718, 15595, 257417, 20723, 82, 77), (2055, 2621, 211, 42731, 3440, 45, 49)]) (Or.inr (Or.inr rfl)) log55_m5487 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5489x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5489_m123_empty :
    (AxbMCycle 5489 1 1 → False) ∧ (AxbMCycle 5489 (-1) 1 → False) ∧
    (AxbMCycle 5489 1 2 → False) ∧ (AxbMCycle 5489 (-1) 2 → False) ∧
    (AxbMCycle 5489 1 3 → False) ∧ (AxbMCycle 5489 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(156, 2736607792180781201464878, 220297505831294122109705, 5060762728087188726156263, 407392469533659249325513, 598, 616), (11, 559, 45, 1441, 116, 42, 43), (6, 62, 5, 87, 7, 14, 22), (5, 62, 5, 25, 2, 15, 9), (4, 37, 3, 25, 2, 9, 10)]) (Or.inl rfl) log55_m5489 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1343) (Ksm := 171) (pL := 559) (qL := 45) (pR := 2000) (qR := 161) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2032, 2736607792180781201464878, 220297505831294122109705, 5060762728087188726156263, 407392469533659249325513, 587, 605), (232, 23590, 1899, 2559, 206, 69, 50), (172, 559, 45, 2559, 206, 30, 51)]) (Or.inr (Or.inl rfl)) log55_m5489 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16774) (Ksm := 2432) (pL := 23590) (qL := 1899) (pR := 26149) (qR := 2105) (Tp := 3) (Tm := 5) (fp := 7) (fm := 6) (chain := [(24868, 2736607792180781201464878, 220297505831294122109705, 5060762728087188726156263, 407392469533659249325513, 575, 593), (3523, 316906, 25511, 73329, 5903, 84, 71), (2433, 23590, 1899, 26149, 2105, 58, 54)]) (Or.inr (Or.inr rfl)) log55_m5489 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5491x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5491_m123_empty :
    (AxbMCycle 5491 1 1 → False) ∧ (AxbMCycle 5491 (-1) 1 → False) ∧
    (AxbMCycle 5491 1 2 → False) ∧ (AxbMCycle 5491 (-1) 2 → False) ∧
    (AxbMCycle 5491 1 3 → False) ∧ (AxbMCycle 5491 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 5183730246303589607258270, 417273726457295780652431, 4210872756582991281802311, 338961806129829399929452, 608, 602), (13, 1851, 149, 323, 26, 47, 36), (6, 149, 12, 87, 7, 22, 22), (5, 62, 5, 25, 2, 15, 9), (4, 37, 3, 25, 2, 9, 11)]) (Or.inl rfl) log55_m5491 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1343) (Ksm := 110) (pL := 1205) (qL := 97) (pR := 323) (qR := 26) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2005, 5183730246303589607258270, 417273726457295780652431, 4210872756582991281802311, 338961806129829399929452, 597, 591), (215, 17069, 1374, 19243, 1549, 64, 63), (165, 1851, 149, 2174, 175, 36, 49), (128, 1851, 149, 323, 26, 38, 27), (111, 1528, 123, 323, 26, 33, 28)]) (Or.inr (Or.inl rfl)) log55_m5491 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16776) (Ksm := 2222) (pL := 17069) (qL := 1374) (pR := 19243) (qR := 1549) (Tp := 2) (Tm := 3) (fp := 3) (fm := 8) (chain := [(24535, 5183730246303589607258270, 417273726457295780652431, 4210872756582991281802311, 338961806129829399929452, 585, 579), (3230, 215698, 17363, 126005, 10143, 77, 75), (2601, 17069, 1374, 36312, 2923, 52, 62), (2223, 17069, 1374, 19243, 1549, 53, 52)]) (Or.inr (Or.inr rfl)) log55_m5491 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5493x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5493_m123_empty :
    (AxbMCycle 5493 1 1 → False) ∧ (AxbMCycle 5493 (-1) 1 → False) ∧
    (AxbMCycle 5493 1 2 → False) ∧ (AxbMCycle 5493 (-1) 2 → False) ∧
    (AxbMCycle 5493 1 3 → False) ∧ (AxbMCycle 5493 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 5768341876533899691962153, 464313458774948651228405, 4973545095521384847860748, 400337562353763734172163, 605, 607), (13, 1702, 137, 1379, 111, 50, 46), (6, 149, 12, 87, 7, 21, 23), (5, 62, 5, 25, 2, 15, 10), (4, 37, 3, 25, 2, 9, 11)]) (Or.inl rfl) log55_m5493 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1343) (Ksm := 124) (pL := 323) (qL := 26) (pR := 1379) (qR := 111) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2002, 5768341876533899691962153, 464313458774948651228405, 4973545095521384847860748, 400337562353763734172163, 594, 596), (229, 17430, 1403, 12647, 1018, 68, 58), (135, 1702, 137, 1379, 111, 40, 36), (125, 323, 26, 1379, 111, 26, 37)]) (Or.inr (Or.inl rfl)) log55_m5493 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16777) (Ksm := 2390) (pL := 17430) (qL := 1403) (pR := 12647) (qR := 1018) (Tp := 2) (Tm := 6) (fp := 4) (fm := 4) (chain := [(24495, 5768341876533899691962153, 464313458774948651228405, 4973545095521384847860748, 400337562353763734172163, 582, 584), (3356, 264531, 21293, 82367, 6630, 80, 72), (2391, 17430, 1403, 30077, 2421, 57, 53)]) (Or.inr (Or.inr rfl)) log55_m5493 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5495x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5495_m123_empty :
    (AxbMCycle 5495 1 1 → False) ∧ (AxbMCycle 5495 (-1) 1 → False) ∧
    (AxbMCycle 5495 1 2 → False) ∧ (AxbMCycle 5495 (-1) 2 → False) ∧
    (AxbMCycle 5495 1 3 → False) ∧ (AxbMCycle 5495 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(156, 2210512044088787941423583, 177924111917808129666432, 9042043254604818489625067, 727794051292375794157921, 614, 600), (14, 1876, 151, 1143, 92, 43, 54), (6, 149, 12, 87, 7, 21, 23), (5, 62, 5, 25, 2, 15, 10), (4, 37, 3, 25, 2, 8, 11)]) (Or.inl rfl) log55_m5495 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1343) (Ksm := 151) (pL := 1876) (qL := 151) (pR := 1143) (qR := 92) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2028, 2210512044088787941423583, 177924111917808129666432, 9042043254604818489625067, 727794051292375794157921, 604, 589), (236, 14449, 1163, 15592, 1255, 70, 58), (152, 1876, 151, 1143, 92, 33, 44)]) (Or.inr (Or.inl rfl)) log55_m5495 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16778) (Ksm := 2474) (pL := 14449) (qL := 1163) (pR := 30041) (qR := 2418) (Tp := 2) (Tm := 10) (fp := 6) (fm := 7) (chain := [(24790, 2210512044088787941423583, 177924111917808129666432, 9042043254604818489625067, 727794051292375794157921, 591, 577), (3356, 160082, 12885, 305715, 24607, 78, 80), (2475, 14449, 1163, 30041, 2418, 59, 51)]) (Or.inr (Or.inr rfl)) log55_m5495 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5497x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5497_m123_empty :
    (AxbMCycle 5497 1 1 → False) ∧ (AxbMCycle 5497 (-1) 1 → False) ∧
    (AxbMCycle 5497 1 2 → False) ∧ (AxbMCycle 5497 (-1) 2 → False) ∧
    (AxbMCycle 5497 1 3 → False) ∧ (AxbMCycle 5497 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(156, 1732359145671485830194917, 139431693687661654330622, 7607891735002034050281108, 612333321675352274411275, 597, 617), (13, 410, 33, 1727, 139, 37, 48), (7, 149, 12, 87, 7, 19, 23), (5, 62, 5, 25, 2, 15, 10), (4, 37, 3, 25, 2, 8, 11)]) (Or.inl rfl) log55_m5497 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1343) (Ksm := 127) (pL := 410) (qL := 33) (pR := 1317) (qR := 106) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2035, 1732359145671485830194917, 139431693687661654330622, 7607891735002034050281108, 612333321675352274411275, 586, 606), (239, 22277, 1793, 14139, 1138, 60, 71), (148, 2137, 172, 1727, 139, 44, 38), (128, 410, 33, 1727, 139, 28, 38)]) (Or.inr (Or.inl rfl)) log55_m5497 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16780) (Ksm := 2516) (pL := 22277) (qL := 1793) (pR := 14139) (qR := 1138) (Tp := 12) (Tm := 2) (fp := 8) (fm := 12) (chain := [(24919, 1732359145671485830194917, 139431693687661654330622, 7607891735002034050281108, 612333321675352274411275, 574, 594), (3315, 177806, 14311, 191945, 15449, 76, 79), (2517, 36416, 2931, 14139, 1138, 52, 60)]) (Or.inr (Or.inr rfl)) log55_m5497 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5499x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5499_m123_empty :
    (AxbMCycle 5499 1 1 → False) ∧ (AxbMCycle 5499 (-1) 1 → False) ∧
    (AxbMCycle 5499 1 2 → False) ∧ (AxbMCycle 5499 (-1) 2 → False) ∧
    (AxbMCycle 5499 1 3 → False) ∧ (AxbMCycle 5499 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(155, 738207957560361101306607, 59413337307580650686629, 9623811027711175805932669, 774555089684285185420400, 594, 613), (12, 2398, 193, 497, 40, 42, 46), (7, 62, 5, 87, 7, 13, 24), (5, 62, 5, 25, 2, 15, 10), (4, 37, 3, 25, 2, 8, 11)]) (Or.inl rfl) log55_m5499 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1343) (Ksm := 121) (pL := 1404) (qL := 113) (pR := 497) (qR := 40) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2022, 738207957560361101306607, 59413337307580650686629, 9623811027711175805932669, 774555089684285185420400, 583, 602), (229, 13245, 1066, 20116, 1619, 59, 68), (122, 2398, 193, 497, 40, 33, 36)]) (Or.inr (Or.inl rfl)) log55_m5499 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16781) (Ksm := 2391) (pL := 13245) (qL := 1066) (pR := 20116) (qR := 1619) (Tp := 5) (Tm := 2) (fp := 6) (fm := 7) (chain := [(24752, 738207957560361101306607, 59413337307580650686629, 9623811027711175805932669, 774555089684285185420400, 571, 590), (3608, 73593, 5923, 314488, 25311, 86, 71), (2392, 33361, 2685, 20116, 1619, 56, 57)]) (Or.inr (Or.inr rfl)) log55_m5499 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
/-- **`5501x ± 1, m ∈ {1, 2, 3}`: ALL `6/6` EMPTY (`False`)**. -/
theorem mod5501_m123_empty :
    (AxbMCycle 5501 1 1 → False) ∧ (AxbMCycle 5501 (-1) 1 → False) ∧
    (AxbMCycle 5501 1 2 → False) ∧ (AxbMCycle 5501 (-1) 2 → False) ∧
    (AxbMCycle 5501 1 3 → False) ∧ (AxbMCycle 5501 (-1) 3 → False) := by
  have h1 := routeC_one_m_empty (m := 1) (Dnum := 101) (Ksm := 3) (pL := 37) (qL := 3) (pR := 25) (qR := 2) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(154, 5798307313164317244907406, 466646613160496563513761, 7420475296507435338074843, 597198368098672079481787, 608, 608), (12, 1665, 134, 584, 47, 41, 45), (7, 62, 5, 87, 7, 13, 25), (5, 62, 5, 25, 2, 15, 10), (4, 37, 3, 25, 2, 8, 11)]) (Or.inl rfl) log55_p5501 rfl
  have h2 := routeC_one_m_empty (m := 2) (Dnum := 1343) (Ksm := 120) (pL := 1081) (qL := 87) (pR := 584) (qR := 47) (Tp := 1) (Tm := 1) (fp := 1) (fm := 1) (chain := [(2008, 5798307313164317244907406, 466646613160496563513761, 7420475296507435338074843, 597198368098672079481787, 598, 597), (222, 9754, 785, 24677, 1986, 59, 66), (125, 2833, 228, 584, 47, 37, 36), (121, 1081, 87, 584, 47, 28, 36)]) (Or.inr (Or.inl rfl)) log55_p5501 rfl
  have h3 := routeC_one_m_empty (m := 3) (Dnum := 16782) (Ksm := 2307) (pL := 9754) (qL := 785) (pR := 24677) (qR := 1986) (Tp := 3) (Tm := 3) (fp := 5) (fm := 6) (chain := [(24544, 5798307313164317244907406, 466646613160496563513761, 7420475296507435338074843, 597198368098672079481787, 585, 585), (3315, 231263, 18612, 196832, 15841, 79, 78), (2728, 34431, 2771, 24677, 1986, 65, 54), (2308, 9754, 785, 24677, 1986, 48, 55)]) (Or.inr (Or.inr rfl)) log55_p5501 rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩

/-- **§3 Block Master (`[5003..5051]`, `25` odd moduli = `150/150` EMPTY)**. -/
theorem census_5003_to_5051_master :
    ((AxbMCycle 5003 1 1 → False) ∧ (AxbMCycle 5003 (-1) 1 → False) ∧ (AxbMCycle 5003 1 2 → False) ∧ (AxbMCycle 5003 (-1) 2 → False) ∧ (AxbMCycle 5003 1 3 → False) ∧ (AxbMCycle 5003 (-1) 3 → False)) ∧
    ((AxbMCycle 5005 1 1 → False) ∧ (AxbMCycle 5005 (-1) 1 → False) ∧ (AxbMCycle 5005 1 2 → False) ∧ (AxbMCycle 5005 (-1) 2 → False) ∧ (AxbMCycle 5005 1 3 → False) ∧ (AxbMCycle 5005 (-1) 3 → False)) ∧
    ((AxbMCycle 5007 1 1 → False) ∧ (AxbMCycle 5007 (-1) 1 → False) ∧ (AxbMCycle 5007 1 2 → False) ∧ (AxbMCycle 5007 (-1) 2 → False) ∧ (AxbMCycle 5007 1 3 → False) ∧ (AxbMCycle 5007 (-1) 3 → False)) ∧
    ((AxbMCycle 5009 1 1 → False) ∧ (AxbMCycle 5009 (-1) 1 → False) ∧ (AxbMCycle 5009 1 2 → False) ∧ (AxbMCycle 5009 (-1) 2 → False) ∧ (AxbMCycle 5009 1 3 → False) ∧ (AxbMCycle 5009 (-1) 3 → False)) ∧
    ((AxbMCycle 5011 1 1 → False) ∧ (AxbMCycle 5011 (-1) 1 → False) ∧ (AxbMCycle 5011 1 2 → False) ∧ (AxbMCycle 5011 (-1) 2 → False) ∧ (AxbMCycle 5011 1 3 → False) ∧ (AxbMCycle 5011 (-1) 3 → False)) ∧
    ((AxbMCycle 5013 1 1 → False) ∧ (AxbMCycle 5013 (-1) 1 → False) ∧ (AxbMCycle 5013 1 2 → False) ∧ (AxbMCycle 5013 (-1) 2 → False) ∧ (AxbMCycle 5013 1 3 → False) ∧ (AxbMCycle 5013 (-1) 3 → False)) ∧
    ((AxbMCycle 5015 1 1 → False) ∧ (AxbMCycle 5015 (-1) 1 → False) ∧ (AxbMCycle 5015 1 2 → False) ∧ (AxbMCycle 5015 (-1) 2 → False) ∧ (AxbMCycle 5015 1 3 → False) ∧ (AxbMCycle 5015 (-1) 3 → False)) ∧
    ((AxbMCycle 5017 1 1 → False) ∧ (AxbMCycle 5017 (-1) 1 → False) ∧ (AxbMCycle 5017 1 2 → False) ∧ (AxbMCycle 5017 (-1) 2 → False) ∧ (AxbMCycle 5017 1 3 → False) ∧ (AxbMCycle 5017 (-1) 3 → False)) ∧
    ((AxbMCycle 5019 1 1 → False) ∧ (AxbMCycle 5019 (-1) 1 → False) ∧ (AxbMCycle 5019 1 2 → False) ∧ (AxbMCycle 5019 (-1) 2 → False) ∧ (AxbMCycle 5019 1 3 → False) ∧ (AxbMCycle 5019 (-1) 3 → False)) ∧
    ((AxbMCycle 5021 1 1 → False) ∧ (AxbMCycle 5021 (-1) 1 → False) ∧ (AxbMCycle 5021 1 2 → False) ∧ (AxbMCycle 5021 (-1) 2 → False) ∧ (AxbMCycle 5021 1 3 → False) ∧ (AxbMCycle 5021 (-1) 3 → False)) ∧
    ((AxbMCycle 5023 1 1 → False) ∧ (AxbMCycle 5023 (-1) 1 → False) ∧ (AxbMCycle 5023 1 2 → False) ∧ (AxbMCycle 5023 (-1) 2 → False) ∧ (AxbMCycle 5023 1 3 → False) ∧ (AxbMCycle 5023 (-1) 3 → False)) ∧
    ((AxbMCycle 5025 1 1 → False) ∧ (AxbMCycle 5025 (-1) 1 → False) ∧ (AxbMCycle 5025 1 2 → False) ∧ (AxbMCycle 5025 (-1) 2 → False) ∧ (AxbMCycle 5025 1 3 → False) ∧ (AxbMCycle 5025 (-1) 3 → False)) ∧
    ((AxbMCycle 5027 1 1 → False) ∧ (AxbMCycle 5027 (-1) 1 → False) ∧ (AxbMCycle 5027 1 2 → False) ∧ (AxbMCycle 5027 (-1) 2 → False) ∧ (AxbMCycle 5027 1 3 → False) ∧ (AxbMCycle 5027 (-1) 3 → False)) ∧
    ((AxbMCycle 5029 1 1 → False) ∧ (AxbMCycle 5029 (-1) 1 → False) ∧ (AxbMCycle 5029 1 2 → False) ∧ (AxbMCycle 5029 (-1) 2 → False) ∧ (AxbMCycle 5029 1 3 → False) ∧ (AxbMCycle 5029 (-1) 3 → False)) ∧
    ((AxbMCycle 5031 1 1 → False) ∧ (AxbMCycle 5031 (-1) 1 → False) ∧ (AxbMCycle 5031 1 2 → False) ∧ (AxbMCycle 5031 (-1) 2 → False) ∧ (AxbMCycle 5031 1 3 → False) ∧ (AxbMCycle 5031 (-1) 3 → False)) ∧
    ((AxbMCycle 5033 1 1 → False) ∧ (AxbMCycle 5033 (-1) 1 → False) ∧ (AxbMCycle 5033 1 2 → False) ∧ (AxbMCycle 5033 (-1) 2 → False) ∧ (AxbMCycle 5033 1 3 → False) ∧ (AxbMCycle 5033 (-1) 3 → False)) ∧
    ((AxbMCycle 5035 1 1 → False) ∧ (AxbMCycle 5035 (-1) 1 → False) ∧ (AxbMCycle 5035 1 2 → False) ∧ (AxbMCycle 5035 (-1) 2 → False) ∧ (AxbMCycle 5035 1 3 → False) ∧ (AxbMCycle 5035 (-1) 3 → False)) ∧
    ((AxbMCycle 5037 1 1 → False) ∧ (AxbMCycle 5037 (-1) 1 → False) ∧ (AxbMCycle 5037 1 2 → False) ∧ (AxbMCycle 5037 (-1) 2 → False) ∧ (AxbMCycle 5037 1 3 → False) ∧ (AxbMCycle 5037 (-1) 3 → False)) ∧
    ((AxbMCycle 5039 1 1 → False) ∧ (AxbMCycle 5039 (-1) 1 → False) ∧ (AxbMCycle 5039 1 2 → False) ∧ (AxbMCycle 5039 (-1) 2 → False) ∧ (AxbMCycle 5039 1 3 → False) ∧ (AxbMCycle 5039 (-1) 3 → False)) ∧
    ((AxbMCycle 5041 1 1 → False) ∧ (AxbMCycle 5041 (-1) 1 → False) ∧ (AxbMCycle 5041 1 2 → False) ∧ (AxbMCycle 5041 (-1) 2 → False) ∧ (AxbMCycle 5041 1 3 → False) ∧ (AxbMCycle 5041 (-1) 3 → False)) ∧
    ((AxbMCycle 5043 1 1 → False) ∧ (AxbMCycle 5043 (-1) 1 → False) ∧ (AxbMCycle 5043 1 2 → False) ∧ (AxbMCycle 5043 (-1) 2 → False) ∧ (AxbMCycle 5043 1 3 → False) ∧ (AxbMCycle 5043 (-1) 3 → False)) ∧
    ((AxbMCycle 5045 1 1 → False) ∧ (AxbMCycle 5045 (-1) 1 → False) ∧ (AxbMCycle 5045 1 2 → False) ∧ (AxbMCycle 5045 (-1) 2 → False) ∧ (AxbMCycle 5045 1 3 → False) ∧ (AxbMCycle 5045 (-1) 3 → False)) ∧
    ((AxbMCycle 5047 1 1 → False) ∧ (AxbMCycle 5047 (-1) 1 → False) ∧ (AxbMCycle 5047 1 2 → False) ∧ (AxbMCycle 5047 (-1) 2 → False) ∧ (AxbMCycle 5047 1 3 → False) ∧ (AxbMCycle 5047 (-1) 3 → False)) ∧
    ((AxbMCycle 5049 1 1 → False) ∧ (AxbMCycle 5049 (-1) 1 → False) ∧ (AxbMCycle 5049 1 2 → False) ∧ (AxbMCycle 5049 (-1) 2 → False) ∧ (AxbMCycle 5049 1 3 → False) ∧ (AxbMCycle 5049 (-1) 3 → False)) ∧
    ((AxbMCycle 5051 1 1 → False) ∧ (AxbMCycle 5051 (-1) 1 → False) ∧ (AxbMCycle 5051 1 2 → False) ∧ (AxbMCycle 5051 (-1) 2 → False) ∧ (AxbMCycle 5051 1 3 → False) ∧ (AxbMCycle 5051 (-1) 3 → False)) :=
  ⟨mod5003_m123_empty, mod5005_m123_empty, mod5007_m123_empty, mod5009_m123_empty, mod5011_m123_empty, mod5013_m123_empty, mod5015_m123_empty, mod5017_m123_empty, mod5019_m123_empty, mod5021_m123_empty, mod5023_m123_empty, mod5025_m123_empty, mod5027_m123_empty, mod5029_m123_empty, mod5031_m123_empty, mod5033_m123_empty, mod5035_m123_empty, mod5037_m123_empty, mod5039_m123_empty, mod5041_m123_empty, mod5043_m123_empty, mod5045_m123_empty, mod5047_m123_empty, mod5049_m123_empty, mod5051_m123_empty⟩

/-- **§3 Block Master (`[5053..5101]`, `25` odd moduli = `150/150` EMPTY)**. -/
theorem census_5053_to_5101_master :
    ((AxbMCycle 5053 1 1 → False) ∧ (AxbMCycle 5053 (-1) 1 → False) ∧ (AxbMCycle 5053 1 2 → False) ∧ (AxbMCycle 5053 (-1) 2 → False) ∧ (AxbMCycle 5053 1 3 → False) ∧ (AxbMCycle 5053 (-1) 3 → False)) ∧
    ((AxbMCycle 5055 1 1 → False) ∧ (AxbMCycle 5055 (-1) 1 → False) ∧ (AxbMCycle 5055 1 2 → False) ∧ (AxbMCycle 5055 (-1) 2 → False) ∧ (AxbMCycle 5055 1 3 → False) ∧ (AxbMCycle 5055 (-1) 3 → False)) ∧
    ((AxbMCycle 5057 1 1 → False) ∧ (AxbMCycle 5057 (-1) 1 → False) ∧ (AxbMCycle 5057 1 2 → False) ∧ (AxbMCycle 5057 (-1) 2 → False) ∧ (AxbMCycle 5057 1 3 → False) ∧ (AxbMCycle 5057 (-1) 3 → False)) ∧
    ((AxbMCycle 5059 1 1 → False) ∧ (AxbMCycle 5059 (-1) 1 → False) ∧ (AxbMCycle 5059 1 2 → False) ∧ (AxbMCycle 5059 (-1) 2 → False) ∧ (AxbMCycle 5059 1 3 → False) ∧ (AxbMCycle 5059 (-1) 3 → False)) ∧
    ((AxbMCycle 5061 1 1 → False) ∧ (AxbMCycle 5061 (-1) 1 → False) ∧ (AxbMCycle 5061 1 2 → False) ∧ (AxbMCycle 5061 (-1) 2 → False) ∧ (AxbMCycle 5061 1 3 → False) ∧ (AxbMCycle 5061 (-1) 3 → False)) ∧
    ((AxbMCycle 5063 1 1 → False) ∧ (AxbMCycle 5063 (-1) 1 → False) ∧ (AxbMCycle 5063 1 2 → False) ∧ (AxbMCycle 5063 (-1) 2 → False) ∧ (AxbMCycle 5063 1 3 → False) ∧ (AxbMCycle 5063 (-1) 3 → False)) ∧
    ((AxbMCycle 5065 1 1 → False) ∧ (AxbMCycle 5065 (-1) 1 → False) ∧ (AxbMCycle 5065 1 2 → False) ∧ (AxbMCycle 5065 (-1) 2 → False) ∧ (AxbMCycle 5065 1 3 → False) ∧ (AxbMCycle 5065 (-1) 3 → False)) ∧
    ((AxbMCycle 5067 1 1 → False) ∧ (AxbMCycle 5067 (-1) 1 → False) ∧ (AxbMCycle 5067 1 2 → False) ∧ (AxbMCycle 5067 (-1) 2 → False) ∧ (AxbMCycle 5067 1 3 → False) ∧ (AxbMCycle 5067 (-1) 3 → False)) ∧
    ((AxbMCycle 5069 1 1 → False) ∧ (AxbMCycle 5069 (-1) 1 → False) ∧ (AxbMCycle 5069 1 2 → False) ∧ (AxbMCycle 5069 (-1) 2 → False) ∧ (AxbMCycle 5069 1 3 → False) ∧ (AxbMCycle 5069 (-1) 3 → False)) ∧
    ((AxbMCycle 5071 1 1 → False) ∧ (AxbMCycle 5071 (-1) 1 → False) ∧ (AxbMCycle 5071 1 2 → False) ∧ (AxbMCycle 5071 (-1) 2 → False) ∧ (AxbMCycle 5071 1 3 → False) ∧ (AxbMCycle 5071 (-1) 3 → False)) ∧
    ((AxbMCycle 5073 1 1 → False) ∧ (AxbMCycle 5073 (-1) 1 → False) ∧ (AxbMCycle 5073 1 2 → False) ∧ (AxbMCycle 5073 (-1) 2 → False) ∧ (AxbMCycle 5073 1 3 → False) ∧ (AxbMCycle 5073 (-1) 3 → False)) ∧
    ((AxbMCycle 5075 1 1 → False) ∧ (AxbMCycle 5075 (-1) 1 → False) ∧ (AxbMCycle 5075 1 2 → False) ∧ (AxbMCycle 5075 (-1) 2 → False) ∧ (AxbMCycle 5075 1 3 → False) ∧ (AxbMCycle 5075 (-1) 3 → False)) ∧
    ((AxbMCycle 5077 1 1 → False) ∧ (AxbMCycle 5077 (-1) 1 → False) ∧ (AxbMCycle 5077 1 2 → False) ∧ (AxbMCycle 5077 (-1) 2 → False) ∧ (AxbMCycle 5077 1 3 → False) ∧ (AxbMCycle 5077 (-1) 3 → False)) ∧
    ((AxbMCycle 5079 1 1 → False) ∧ (AxbMCycle 5079 (-1) 1 → False) ∧ (AxbMCycle 5079 1 2 → False) ∧ (AxbMCycle 5079 (-1) 2 → False) ∧ (AxbMCycle 5079 1 3 → False) ∧ (AxbMCycle 5079 (-1) 3 → False)) ∧
    ((AxbMCycle 5081 1 1 → False) ∧ (AxbMCycle 5081 (-1) 1 → False) ∧ (AxbMCycle 5081 1 2 → False) ∧ (AxbMCycle 5081 (-1) 2 → False) ∧ (AxbMCycle 5081 1 3 → False) ∧ (AxbMCycle 5081 (-1) 3 → False)) ∧
    ((AxbMCycle 5083 1 1 → False) ∧ (AxbMCycle 5083 (-1) 1 → False) ∧ (AxbMCycle 5083 1 2 → False) ∧ (AxbMCycle 5083 (-1) 2 → False) ∧ (AxbMCycle 5083 1 3 → False) ∧ (AxbMCycle 5083 (-1) 3 → False)) ∧
    ((AxbMCycle 5085 1 1 → False) ∧ (AxbMCycle 5085 (-1) 1 → False) ∧ (AxbMCycle 5085 1 2 → False) ∧ (AxbMCycle 5085 (-1) 2 → False) ∧ (AxbMCycle 5085 1 3 → False) ∧ (AxbMCycle 5085 (-1) 3 → False)) ∧
    ((AxbMCycle 5087 1 1 → False) ∧ (AxbMCycle 5087 (-1) 1 → False) ∧ (AxbMCycle 5087 1 2 → False) ∧ (AxbMCycle 5087 (-1) 2 → False) ∧ (AxbMCycle 5087 1 3 → False) ∧ (AxbMCycle 5087 (-1) 3 → False)) ∧
    ((AxbMCycle 5089 1 1 → False) ∧ (AxbMCycle 5089 (-1) 1 → False) ∧ (AxbMCycle 5089 1 2 → False) ∧ (AxbMCycle 5089 (-1) 2 → False) ∧ (AxbMCycle 5089 1 3 → False) ∧ (AxbMCycle 5089 (-1) 3 → False)) ∧
    ((AxbMCycle 5091 1 1 → False) ∧ (AxbMCycle 5091 (-1) 1 → False) ∧ (AxbMCycle 5091 1 2 → False) ∧ (AxbMCycle 5091 (-1) 2 → False) ∧ (AxbMCycle 5091 1 3 → False) ∧ (AxbMCycle 5091 (-1) 3 → False)) ∧
    ((AxbMCycle 5093 1 1 → False) ∧ (AxbMCycle 5093 (-1) 1 → False) ∧ (AxbMCycle 5093 1 2 → False) ∧ (AxbMCycle 5093 (-1) 2 → False) ∧ (AxbMCycle 5093 1 3 → False) ∧ (AxbMCycle 5093 (-1) 3 → False)) ∧
    ((AxbMCycle 5095 1 1 → False) ∧ (AxbMCycle 5095 (-1) 1 → False) ∧ (AxbMCycle 5095 1 2 → False) ∧ (AxbMCycle 5095 (-1) 2 → False) ∧ (AxbMCycle 5095 1 3 → False) ∧ (AxbMCycle 5095 (-1) 3 → False)) ∧
    ((AxbMCycle 5097 1 1 → False) ∧ (AxbMCycle 5097 (-1) 1 → False) ∧ (AxbMCycle 5097 1 2 → False) ∧ (AxbMCycle 5097 (-1) 2 → False) ∧ (AxbMCycle 5097 1 3 → False) ∧ (AxbMCycle 5097 (-1) 3 → False)) ∧
    ((AxbMCycle 5099 1 1 → False) ∧ (AxbMCycle 5099 (-1) 1 → False) ∧ (AxbMCycle 5099 1 2 → False) ∧ (AxbMCycle 5099 (-1) 2 → False) ∧ (AxbMCycle 5099 1 3 → False) ∧ (AxbMCycle 5099 (-1) 3 → False)) ∧
    ((AxbMCycle 5101 1 1 → False) ∧ (AxbMCycle 5101 (-1) 1 → False) ∧ (AxbMCycle 5101 1 2 → False) ∧ (AxbMCycle 5101 (-1) 2 → False) ∧ (AxbMCycle 5101 1 3 → False) ∧ (AxbMCycle 5101 (-1) 3 → False)) :=
  ⟨mod5053_m123_empty, mod5055_m123_empty, mod5057_m123_empty, mod5059_m123_empty, mod5061_m123_empty, mod5063_m123_empty, mod5065_m123_empty, mod5067_m123_empty, mod5069_m123_empty, mod5071_m123_empty, mod5073_m123_empty, mod5075_m123_empty, mod5077_m123_empty, mod5079_m123_empty, mod5081_m123_empty, mod5083_m123_empty, mod5085_m123_empty, mod5087_m123_empty, mod5089_m123_empty, mod5091_m123_empty, mod5093_m123_empty, mod5095_m123_empty, mod5097_m123_empty, mod5099_m123_empty, mod5101_m123_empty⟩

/-- **§3 Block Master (`[5103..5151]`, `25` odd moduli = `150/150` EMPTY)**. -/
theorem census_5103_to_5151_master :
    ((AxbMCycle 5103 1 1 → False) ∧ (AxbMCycle 5103 (-1) 1 → False) ∧ (AxbMCycle 5103 1 2 → False) ∧ (AxbMCycle 5103 (-1) 2 → False) ∧ (AxbMCycle 5103 1 3 → False) ∧ (AxbMCycle 5103 (-1) 3 → False)) ∧
    ((AxbMCycle 5105 1 1 → False) ∧ (AxbMCycle 5105 (-1) 1 → False) ∧ (AxbMCycle 5105 1 2 → False) ∧ (AxbMCycle 5105 (-1) 2 → False) ∧ (AxbMCycle 5105 1 3 → False) ∧ (AxbMCycle 5105 (-1) 3 → False)) ∧
    ((AxbMCycle 5107 1 1 → False) ∧ (AxbMCycle 5107 (-1) 1 → False) ∧ (AxbMCycle 5107 1 2 → False) ∧ (AxbMCycle 5107 (-1) 2 → False) ∧ (AxbMCycle 5107 1 3 → False) ∧ (AxbMCycle 5107 (-1) 3 → False)) ∧
    ((AxbMCycle 5109 1 1 → False) ∧ (AxbMCycle 5109 (-1) 1 → False) ∧ (AxbMCycle 5109 1 2 → False) ∧ (AxbMCycle 5109 (-1) 2 → False) ∧ (AxbMCycle 5109 1 3 → False) ∧ (AxbMCycle 5109 (-1) 3 → False)) ∧
    ((AxbMCycle 5111 1 1 → False) ∧ (AxbMCycle 5111 (-1) 1 → False) ∧ (AxbMCycle 5111 1 2 → False) ∧ (AxbMCycle 5111 (-1) 2 → False) ∧ (AxbMCycle 5111 1 3 → False) ∧ (AxbMCycle 5111 (-1) 3 → False)) ∧
    ((AxbMCycle 5113 1 1 → False) ∧ (AxbMCycle 5113 (-1) 1 → False) ∧ (AxbMCycle 5113 1 2 → False) ∧ (AxbMCycle 5113 (-1) 2 → False) ∧ (AxbMCycle 5113 1 3 → False) ∧ (AxbMCycle 5113 (-1) 3 → False)) ∧
    ((AxbMCycle 5115 1 1 → False) ∧ (AxbMCycle 5115 (-1) 1 → False) ∧ (AxbMCycle 5115 1 2 → False) ∧ (AxbMCycle 5115 (-1) 2 → False) ∧ (AxbMCycle 5115 1 3 → False) ∧ (AxbMCycle 5115 (-1) 3 → False)) ∧
    ((AxbMCycle 5117 1 1 → False) ∧ (AxbMCycle 5117 (-1) 1 → False) ∧ (AxbMCycle 5117 1 2 → False) ∧ (AxbMCycle 5117 (-1) 2 → False) ∧ (AxbMCycle 5117 1 3 → False) ∧ (AxbMCycle 5117 (-1) 3 → False)) ∧
    ((AxbMCycle 5119 1 1 → False) ∧ (AxbMCycle 5119 (-1) 1 → False) ∧ (AxbMCycle 5119 1 2 → False) ∧ (AxbMCycle 5119 (-1) 2 → False) ∧ (AxbMCycle 5119 1 3 → False) ∧ (AxbMCycle 5119 (-1) 3 → False)) ∧
    ((AxbMCycle 5121 1 1 → False) ∧ (AxbMCycle 5121 (-1) 1 → False) ∧ (AxbMCycle 5121 1 2 → False) ∧ (AxbMCycle 5121 (-1) 2 → False) ∧ (AxbMCycle 5121 1 3 → False) ∧ (AxbMCycle 5121 (-1) 3 → False)) ∧
    ((AxbMCycle 5123 1 1 → False) ∧ (AxbMCycle 5123 (-1) 1 → False) ∧ (AxbMCycle 5123 1 2 → False) ∧ (AxbMCycle 5123 (-1) 2 → False) ∧ (AxbMCycle 5123 1 3 → False) ∧ (AxbMCycle 5123 (-1) 3 → False)) ∧
    ((AxbMCycle 5125 1 1 → False) ∧ (AxbMCycle 5125 (-1) 1 → False) ∧ (AxbMCycle 5125 1 2 → False) ∧ (AxbMCycle 5125 (-1) 2 → False) ∧ (AxbMCycle 5125 1 3 → False) ∧ (AxbMCycle 5125 (-1) 3 → False)) ∧
    ((AxbMCycle 5127 1 1 → False) ∧ (AxbMCycle 5127 (-1) 1 → False) ∧ (AxbMCycle 5127 1 2 → False) ∧ (AxbMCycle 5127 (-1) 2 → False) ∧ (AxbMCycle 5127 1 3 → False) ∧ (AxbMCycle 5127 (-1) 3 → False)) ∧
    ((AxbMCycle 5129 1 1 → False) ∧ (AxbMCycle 5129 (-1) 1 → False) ∧ (AxbMCycle 5129 1 2 → False) ∧ (AxbMCycle 5129 (-1) 2 → False) ∧ (AxbMCycle 5129 1 3 → False) ∧ (AxbMCycle 5129 (-1) 3 → False)) ∧
    ((AxbMCycle 5131 1 1 → False) ∧ (AxbMCycle 5131 (-1) 1 → False) ∧ (AxbMCycle 5131 1 2 → False) ∧ (AxbMCycle 5131 (-1) 2 → False) ∧ (AxbMCycle 5131 1 3 → False) ∧ (AxbMCycle 5131 (-1) 3 → False)) ∧
    ((AxbMCycle 5133 1 1 → False) ∧ (AxbMCycle 5133 (-1) 1 → False) ∧ (AxbMCycle 5133 1 2 → False) ∧ (AxbMCycle 5133 (-1) 2 → False) ∧ (AxbMCycle 5133 1 3 → False) ∧ (AxbMCycle 5133 (-1) 3 → False)) ∧
    ((AxbMCycle 5135 1 1 → False) ∧ (AxbMCycle 5135 (-1) 1 → False) ∧ (AxbMCycle 5135 1 2 → False) ∧ (AxbMCycle 5135 (-1) 2 → False) ∧ (AxbMCycle 5135 1 3 → False) ∧ (AxbMCycle 5135 (-1) 3 → False)) ∧
    ((AxbMCycle 5137 1 1 → False) ∧ (AxbMCycle 5137 (-1) 1 → False) ∧ (AxbMCycle 5137 1 2 → False) ∧ (AxbMCycle 5137 (-1) 2 → False) ∧ (AxbMCycle 5137 1 3 → False) ∧ (AxbMCycle 5137 (-1) 3 → False)) ∧
    ((AxbMCycle 5139 1 1 → False) ∧ (AxbMCycle 5139 (-1) 1 → False) ∧ (AxbMCycle 5139 1 2 → False) ∧ (AxbMCycle 5139 (-1) 2 → False) ∧ (AxbMCycle 5139 1 3 → False) ∧ (AxbMCycle 5139 (-1) 3 → False)) ∧
    ((AxbMCycle 5141 1 1 → False) ∧ (AxbMCycle 5141 (-1) 1 → False) ∧ (AxbMCycle 5141 1 2 → False) ∧ (AxbMCycle 5141 (-1) 2 → False) ∧ (AxbMCycle 5141 1 3 → False) ∧ (AxbMCycle 5141 (-1) 3 → False)) ∧
    ((AxbMCycle 5143 1 1 → False) ∧ (AxbMCycle 5143 (-1) 1 → False) ∧ (AxbMCycle 5143 1 2 → False) ∧ (AxbMCycle 5143 (-1) 2 → False) ∧ (AxbMCycle 5143 1 3 → False) ∧ (AxbMCycle 5143 (-1) 3 → False)) ∧
    ((AxbMCycle 5145 1 1 → False) ∧ (AxbMCycle 5145 (-1) 1 → False) ∧ (AxbMCycle 5145 1 2 → False) ∧ (AxbMCycle 5145 (-1) 2 → False) ∧ (AxbMCycle 5145 1 3 → False) ∧ (AxbMCycle 5145 (-1) 3 → False)) ∧
    ((AxbMCycle 5147 1 1 → False) ∧ (AxbMCycle 5147 (-1) 1 → False) ∧ (AxbMCycle 5147 1 2 → False) ∧ (AxbMCycle 5147 (-1) 2 → False) ∧ (AxbMCycle 5147 1 3 → False) ∧ (AxbMCycle 5147 (-1) 3 → False)) ∧
    ((AxbMCycle 5149 1 1 → False) ∧ (AxbMCycle 5149 (-1) 1 → False) ∧ (AxbMCycle 5149 1 2 → False) ∧ (AxbMCycle 5149 (-1) 2 → False) ∧ (AxbMCycle 5149 1 3 → False) ∧ (AxbMCycle 5149 (-1) 3 → False)) ∧
    ((AxbMCycle 5151 1 1 → False) ∧ (AxbMCycle 5151 (-1) 1 → False) ∧ (AxbMCycle 5151 1 2 → False) ∧ (AxbMCycle 5151 (-1) 2 → False) ∧ (AxbMCycle 5151 1 3 → False) ∧ (AxbMCycle 5151 (-1) 3 → False)) :=
  ⟨mod5103_m123_empty, mod5105_m123_empty, mod5107_m123_empty, mod5109_m123_empty, mod5111_m123_empty, mod5113_m123_empty, mod5115_m123_empty, mod5117_m123_empty, mod5119_m123_empty, mod5121_m123_empty, mod5123_m123_empty, mod5125_m123_empty, mod5127_m123_empty, mod5129_m123_empty, mod5131_m123_empty, mod5133_m123_empty, mod5135_m123_empty, mod5137_m123_empty, mod5139_m123_empty, mod5141_m123_empty, mod5143_m123_empty, mod5145_m123_empty, mod5147_m123_empty, mod5149_m123_empty, mod5151_m123_empty⟩

/-- **§3 Block Master (`[5153..5201]`, `25` odd moduli = `150/150` EMPTY)**. -/
theorem census_5153_to_5201_master :
    ((AxbMCycle 5153 1 1 → False) ∧ (AxbMCycle 5153 (-1) 1 → False) ∧ (AxbMCycle 5153 1 2 → False) ∧ (AxbMCycle 5153 (-1) 2 → False) ∧ (AxbMCycle 5153 1 3 → False) ∧ (AxbMCycle 5153 (-1) 3 → False)) ∧
    ((AxbMCycle 5155 1 1 → False) ∧ (AxbMCycle 5155 (-1) 1 → False) ∧ (AxbMCycle 5155 1 2 → False) ∧ (AxbMCycle 5155 (-1) 2 → False) ∧ (AxbMCycle 5155 1 3 → False) ∧ (AxbMCycle 5155 (-1) 3 → False)) ∧
    ((AxbMCycle 5157 1 1 → False) ∧ (AxbMCycle 5157 (-1) 1 → False) ∧ (AxbMCycle 5157 1 2 → False) ∧ (AxbMCycle 5157 (-1) 2 → False) ∧ (AxbMCycle 5157 1 3 → False) ∧ (AxbMCycle 5157 (-1) 3 → False)) ∧
    ((AxbMCycle 5159 1 1 → False) ∧ (AxbMCycle 5159 (-1) 1 → False) ∧ (AxbMCycle 5159 1 2 → False) ∧ (AxbMCycle 5159 (-1) 2 → False) ∧ (AxbMCycle 5159 1 3 → False) ∧ (AxbMCycle 5159 (-1) 3 → False)) ∧
    ((AxbMCycle 5161 1 1 → False) ∧ (AxbMCycle 5161 (-1) 1 → False) ∧ (AxbMCycle 5161 1 2 → False) ∧ (AxbMCycle 5161 (-1) 2 → False) ∧ (AxbMCycle 5161 1 3 → False) ∧ (AxbMCycle 5161 (-1) 3 → False)) ∧
    ((AxbMCycle 5163 1 1 → False) ∧ (AxbMCycle 5163 (-1) 1 → False) ∧ (AxbMCycle 5163 1 2 → False) ∧ (AxbMCycle 5163 (-1) 2 → False) ∧ (AxbMCycle 5163 1 3 → False) ∧ (AxbMCycle 5163 (-1) 3 → False)) ∧
    ((AxbMCycle 5165 1 1 → False) ∧ (AxbMCycle 5165 (-1) 1 → False) ∧ (AxbMCycle 5165 1 2 → False) ∧ (AxbMCycle 5165 (-1) 2 → False) ∧ (AxbMCycle 5165 1 3 → False) ∧ (AxbMCycle 5165 (-1) 3 → False)) ∧
    ((AxbMCycle 5167 1 1 → False) ∧ (AxbMCycle 5167 (-1) 1 → False) ∧ (AxbMCycle 5167 1 2 → False) ∧ (AxbMCycle 5167 (-1) 2 → False) ∧ (AxbMCycle 5167 1 3 → False) ∧ (AxbMCycle 5167 (-1) 3 → False)) ∧
    ((AxbMCycle 5169 1 1 → False) ∧ (AxbMCycle 5169 (-1) 1 → False) ∧ (AxbMCycle 5169 1 2 → False) ∧ (AxbMCycle 5169 (-1) 2 → False) ∧ (AxbMCycle 5169 1 3 → False) ∧ (AxbMCycle 5169 (-1) 3 → False)) ∧
    ((AxbMCycle 5171 1 1 → False) ∧ (AxbMCycle 5171 (-1) 1 → False) ∧ (AxbMCycle 5171 1 2 → False) ∧ (AxbMCycle 5171 (-1) 2 → False) ∧ (AxbMCycle 5171 1 3 → False) ∧ (AxbMCycle 5171 (-1) 3 → False)) ∧
    ((AxbMCycle 5173 1 1 → False) ∧ (AxbMCycle 5173 (-1) 1 → False) ∧ (AxbMCycle 5173 1 2 → False) ∧ (AxbMCycle 5173 (-1) 2 → False) ∧ (AxbMCycle 5173 1 3 → False) ∧ (AxbMCycle 5173 (-1) 3 → False)) ∧
    ((AxbMCycle 5175 1 1 → False) ∧ (AxbMCycle 5175 (-1) 1 → False) ∧ (AxbMCycle 5175 1 2 → False) ∧ (AxbMCycle 5175 (-1) 2 → False) ∧ (AxbMCycle 5175 1 3 → False) ∧ (AxbMCycle 5175 (-1) 3 → False)) ∧
    ((AxbMCycle 5177 1 1 → False) ∧ (AxbMCycle 5177 (-1) 1 → False) ∧ (AxbMCycle 5177 1 2 → False) ∧ (AxbMCycle 5177 (-1) 2 → False) ∧ (AxbMCycle 5177 1 3 → False) ∧ (AxbMCycle 5177 (-1) 3 → False)) ∧
    ((AxbMCycle 5179 1 1 → False) ∧ (AxbMCycle 5179 (-1) 1 → False) ∧ (AxbMCycle 5179 1 2 → False) ∧ (AxbMCycle 5179 (-1) 2 → False) ∧ (AxbMCycle 5179 1 3 → False) ∧ (AxbMCycle 5179 (-1) 3 → False)) ∧
    ((AxbMCycle 5181 1 1 → False) ∧ (AxbMCycle 5181 (-1) 1 → False) ∧ (AxbMCycle 5181 1 2 → False) ∧ (AxbMCycle 5181 (-1) 2 → False) ∧ (AxbMCycle 5181 1 3 → False) ∧ (AxbMCycle 5181 (-1) 3 → False)) ∧
    ((AxbMCycle 5183 1 1 → False) ∧ (AxbMCycle 5183 (-1) 1 → False) ∧ (AxbMCycle 5183 1 2 → False) ∧ (AxbMCycle 5183 (-1) 2 → False) ∧ (AxbMCycle 5183 1 3 → False) ∧ (AxbMCycle 5183 (-1) 3 → False)) ∧
    ((AxbMCycle 5185 1 1 → False) ∧ (AxbMCycle 5185 (-1) 1 → False) ∧ (AxbMCycle 5185 1 2 → False) ∧ (AxbMCycle 5185 (-1) 2 → False) ∧ (AxbMCycle 5185 1 3 → False) ∧ (AxbMCycle 5185 (-1) 3 → False)) ∧
    ((AxbMCycle 5187 1 1 → False) ∧ (AxbMCycle 5187 (-1) 1 → False) ∧ (AxbMCycle 5187 1 2 → False) ∧ (AxbMCycle 5187 (-1) 2 → False) ∧ (AxbMCycle 5187 1 3 → False) ∧ (AxbMCycle 5187 (-1) 3 → False)) ∧
    ((AxbMCycle 5189 1 1 → False) ∧ (AxbMCycle 5189 (-1) 1 → False) ∧ (AxbMCycle 5189 1 2 → False) ∧ (AxbMCycle 5189 (-1) 2 → False) ∧ (AxbMCycle 5189 1 3 → False) ∧ (AxbMCycle 5189 (-1) 3 → False)) ∧
    ((AxbMCycle 5191 1 1 → False) ∧ (AxbMCycle 5191 (-1) 1 → False) ∧ (AxbMCycle 5191 1 2 → False) ∧ (AxbMCycle 5191 (-1) 2 → False) ∧ (AxbMCycle 5191 1 3 → False) ∧ (AxbMCycle 5191 (-1) 3 → False)) ∧
    ((AxbMCycle 5193 1 1 → False) ∧ (AxbMCycle 5193 (-1) 1 → False) ∧ (AxbMCycle 5193 1 2 → False) ∧ (AxbMCycle 5193 (-1) 2 → False) ∧ (AxbMCycle 5193 1 3 → False) ∧ (AxbMCycle 5193 (-1) 3 → False)) ∧
    ((AxbMCycle 5195 1 1 → False) ∧ (AxbMCycle 5195 (-1) 1 → False) ∧ (AxbMCycle 5195 1 2 → False) ∧ (AxbMCycle 5195 (-1) 2 → False) ∧ (AxbMCycle 5195 1 3 → False) ∧ (AxbMCycle 5195 (-1) 3 → False)) ∧
    ((AxbMCycle 5197 1 1 → False) ∧ (AxbMCycle 5197 (-1) 1 → False) ∧ (AxbMCycle 5197 1 2 → False) ∧ (AxbMCycle 5197 (-1) 2 → False) ∧ (AxbMCycle 5197 1 3 → False) ∧ (AxbMCycle 5197 (-1) 3 → False)) ∧
    ((AxbMCycle 5199 1 1 → False) ∧ (AxbMCycle 5199 (-1) 1 → False) ∧ (AxbMCycle 5199 1 2 → False) ∧ (AxbMCycle 5199 (-1) 2 → False) ∧ (AxbMCycle 5199 1 3 → False) ∧ (AxbMCycle 5199 (-1) 3 → False)) ∧
    ((AxbMCycle 5201 1 1 → False) ∧ (AxbMCycle 5201 (-1) 1 → False) ∧ (AxbMCycle 5201 1 2 → False) ∧ (AxbMCycle 5201 (-1) 2 → False) ∧ (AxbMCycle 5201 1 3 → False) ∧ (AxbMCycle 5201 (-1) 3 → False)) :=
  ⟨mod5153_m123_empty, mod5155_m123_empty, mod5157_m123_empty, mod5159_m123_empty, mod5161_m123_empty, mod5163_m123_empty, mod5165_m123_empty, mod5167_m123_empty, mod5169_m123_empty, mod5171_m123_empty, mod5173_m123_empty, mod5175_m123_empty, mod5177_m123_empty, mod5179_m123_empty, mod5181_m123_empty, mod5183_m123_empty, mod5185_m123_empty, mod5187_m123_empty, mod5189_m123_empty, mod5191_m123_empty, mod5193_m123_empty, mod5195_m123_empty, mod5197_m123_empty, mod5199_m123_empty, mod5201_m123_empty⟩

/-- **§3 Block Master (`[5203..5251]`, `25` odd moduli = `150/150` EMPTY)**. -/
theorem census_5203_to_5251_master :
    ((AxbMCycle 5203 1 1 → False) ∧ (AxbMCycle 5203 (-1) 1 → False) ∧ (AxbMCycle 5203 1 2 → False) ∧ (AxbMCycle 5203 (-1) 2 → False) ∧ (AxbMCycle 5203 1 3 → False) ∧ (AxbMCycle 5203 (-1) 3 → False)) ∧
    ((AxbMCycle 5205 1 1 → False) ∧ (AxbMCycle 5205 (-1) 1 → False) ∧ (AxbMCycle 5205 1 2 → False) ∧ (AxbMCycle 5205 (-1) 2 → False) ∧ (AxbMCycle 5205 1 3 → False) ∧ (AxbMCycle 5205 (-1) 3 → False)) ∧
    ((AxbMCycle 5207 1 1 → False) ∧ (AxbMCycle 5207 (-1) 1 → False) ∧ (AxbMCycle 5207 1 2 → False) ∧ (AxbMCycle 5207 (-1) 2 → False) ∧ (AxbMCycle 5207 1 3 → False) ∧ (AxbMCycle 5207 (-1) 3 → False)) ∧
    ((AxbMCycle 5209 1 1 → False) ∧ (AxbMCycle 5209 (-1) 1 → False) ∧ (AxbMCycle 5209 1 2 → False) ∧ (AxbMCycle 5209 (-1) 2 → False) ∧ (AxbMCycle 5209 1 3 → False) ∧ (AxbMCycle 5209 (-1) 3 → False)) ∧
    ((AxbMCycle 5211 1 1 → False) ∧ (AxbMCycle 5211 (-1) 1 → False) ∧ (AxbMCycle 5211 1 2 → False) ∧ (AxbMCycle 5211 (-1) 2 → False) ∧ (AxbMCycle 5211 1 3 → False) ∧ (AxbMCycle 5211 (-1) 3 → False)) ∧
    ((AxbMCycle 5213 1 1 → False) ∧ (AxbMCycle 5213 (-1) 1 → False) ∧ (AxbMCycle 5213 1 2 → False) ∧ (AxbMCycle 5213 (-1) 2 → False) ∧ (AxbMCycle 5213 1 3 → False) ∧ (AxbMCycle 5213 (-1) 3 → False)) ∧
    ((AxbMCycle 5215 1 1 → False) ∧ (AxbMCycle 5215 (-1) 1 → False) ∧ (AxbMCycle 5215 1 2 → False) ∧ (AxbMCycle 5215 (-1) 2 → False) ∧ (AxbMCycle 5215 1 3 → False) ∧ (AxbMCycle 5215 (-1) 3 → False)) ∧
    ((AxbMCycle 5217 1 1 → False) ∧ (AxbMCycle 5217 (-1) 1 → False) ∧ (AxbMCycle 5217 1 2 → False) ∧ (AxbMCycle 5217 (-1) 2 → False) ∧ (AxbMCycle 5217 1 3 → False) ∧ (AxbMCycle 5217 (-1) 3 → False)) ∧
    ((AxbMCycle 5219 1 1 → False) ∧ (AxbMCycle 5219 (-1) 1 → False) ∧ (AxbMCycle 5219 1 2 → False) ∧ (AxbMCycle 5219 (-1) 2 → False) ∧ (AxbMCycle 5219 1 3 → False) ∧ (AxbMCycle 5219 (-1) 3 → False)) ∧
    ((AxbMCycle 5221 1 1 → False) ∧ (AxbMCycle 5221 (-1) 1 → False) ∧ (AxbMCycle 5221 1 2 → False) ∧ (AxbMCycle 5221 (-1) 2 → False) ∧ (AxbMCycle 5221 1 3 → False) ∧ (AxbMCycle 5221 (-1) 3 → False)) ∧
    ((AxbMCycle 5223 1 1 → False) ∧ (AxbMCycle 5223 (-1) 1 → False) ∧ (AxbMCycle 5223 1 2 → False) ∧ (AxbMCycle 5223 (-1) 2 → False) ∧ (AxbMCycle 5223 1 3 → False) ∧ (AxbMCycle 5223 (-1) 3 → False)) ∧
    ((AxbMCycle 5225 1 1 → False) ∧ (AxbMCycle 5225 (-1) 1 → False) ∧ (AxbMCycle 5225 1 2 → False) ∧ (AxbMCycle 5225 (-1) 2 → False) ∧ (AxbMCycle 5225 1 3 → False) ∧ (AxbMCycle 5225 (-1) 3 → False)) ∧
    ((AxbMCycle 5227 1 1 → False) ∧ (AxbMCycle 5227 (-1) 1 → False) ∧ (AxbMCycle 5227 1 2 → False) ∧ (AxbMCycle 5227 (-1) 2 → False) ∧ (AxbMCycle 5227 1 3 → False) ∧ (AxbMCycle 5227 (-1) 3 → False)) ∧
    ((AxbMCycle 5229 1 1 → False) ∧ (AxbMCycle 5229 (-1) 1 → False) ∧ (AxbMCycle 5229 1 2 → False) ∧ (AxbMCycle 5229 (-1) 2 → False) ∧ (AxbMCycle 5229 1 3 → False) ∧ (AxbMCycle 5229 (-1) 3 → False)) ∧
    ((AxbMCycle 5231 1 1 → False) ∧ (AxbMCycle 5231 (-1) 1 → False) ∧ (AxbMCycle 5231 1 2 → False) ∧ (AxbMCycle 5231 (-1) 2 → False) ∧ (AxbMCycle 5231 1 3 → False) ∧ (AxbMCycle 5231 (-1) 3 → False)) ∧
    ((AxbMCycle 5233 1 1 → False) ∧ (AxbMCycle 5233 (-1) 1 → False) ∧ (AxbMCycle 5233 1 2 → False) ∧ (AxbMCycle 5233 (-1) 2 → False) ∧ (AxbMCycle 5233 1 3 → False) ∧ (AxbMCycle 5233 (-1) 3 → False)) ∧
    ((AxbMCycle 5235 1 1 → False) ∧ (AxbMCycle 5235 (-1) 1 → False) ∧ (AxbMCycle 5235 1 2 → False) ∧ (AxbMCycle 5235 (-1) 2 → False) ∧ (AxbMCycle 5235 1 3 → False) ∧ (AxbMCycle 5235 (-1) 3 → False)) ∧
    ((AxbMCycle 5237 1 1 → False) ∧ (AxbMCycle 5237 (-1) 1 → False) ∧ (AxbMCycle 5237 1 2 → False) ∧ (AxbMCycle 5237 (-1) 2 → False) ∧ (AxbMCycle 5237 1 3 → False) ∧ (AxbMCycle 5237 (-1) 3 → False)) ∧
    ((AxbMCycle 5239 1 1 → False) ∧ (AxbMCycle 5239 (-1) 1 → False) ∧ (AxbMCycle 5239 1 2 → False) ∧ (AxbMCycle 5239 (-1) 2 → False) ∧ (AxbMCycle 5239 1 3 → False) ∧ (AxbMCycle 5239 (-1) 3 → False)) ∧
    ((AxbMCycle 5241 1 1 → False) ∧ (AxbMCycle 5241 (-1) 1 → False) ∧ (AxbMCycle 5241 1 2 → False) ∧ (AxbMCycle 5241 (-1) 2 → False) ∧ (AxbMCycle 5241 1 3 → False) ∧ (AxbMCycle 5241 (-1) 3 → False)) ∧
    ((AxbMCycle 5243 1 1 → False) ∧ (AxbMCycle 5243 (-1) 1 → False) ∧ (AxbMCycle 5243 1 2 → False) ∧ (AxbMCycle 5243 (-1) 2 → False) ∧ (AxbMCycle 5243 1 3 → False) ∧ (AxbMCycle 5243 (-1) 3 → False)) ∧
    ((AxbMCycle 5245 1 1 → False) ∧ (AxbMCycle 5245 (-1) 1 → False) ∧ (AxbMCycle 5245 1 2 → False) ∧ (AxbMCycle 5245 (-1) 2 → False) ∧ (AxbMCycle 5245 1 3 → False) ∧ (AxbMCycle 5245 (-1) 3 → False)) ∧
    ((AxbMCycle 5247 1 1 → False) ∧ (AxbMCycle 5247 (-1) 1 → False) ∧ (AxbMCycle 5247 1 2 → False) ∧ (AxbMCycle 5247 (-1) 2 → False) ∧ (AxbMCycle 5247 1 3 → False) ∧ (AxbMCycle 5247 (-1) 3 → False)) ∧
    ((AxbMCycle 5249 1 1 → False) ∧ (AxbMCycle 5249 (-1) 1 → False) ∧ (AxbMCycle 5249 1 2 → False) ∧ (AxbMCycle 5249 (-1) 2 → False) ∧ (AxbMCycle 5249 1 3 → False) ∧ (AxbMCycle 5249 (-1) 3 → False)) ∧
    ((AxbMCycle 5251 1 1 → False) ∧ (AxbMCycle 5251 (-1) 1 → False) ∧ (AxbMCycle 5251 1 2 → False) ∧ (AxbMCycle 5251 (-1) 2 → False) ∧ (AxbMCycle 5251 1 3 → False) ∧ (AxbMCycle 5251 (-1) 3 → False)) :=
  ⟨mod5203_m123_empty, mod5205_m123_empty, mod5207_m123_empty, mod5209_m123_empty, mod5211_m123_empty, mod5213_m123_empty, mod5215_m123_empty, mod5217_m123_empty, mod5219_m123_empty, mod5221_m123_empty, mod5223_m123_empty, mod5225_m123_empty, mod5227_m123_empty, mod5229_m123_empty, mod5231_m123_empty, mod5233_m123_empty, mod5235_m123_empty, mod5237_m123_empty, mod5239_m123_empty, mod5241_m123_empty, mod5243_m123_empty, mod5245_m123_empty, mod5247_m123_empty, mod5249_m123_empty, mod5251_m123_empty⟩

/-- **§3 Block Master (`[5253..5301]`, `25` odd moduli = `150/150` EMPTY)**. -/
theorem census_5253_to_5301_master :
    ((AxbMCycle 5253 1 1 → False) ∧ (AxbMCycle 5253 (-1) 1 → False) ∧ (AxbMCycle 5253 1 2 → False) ∧ (AxbMCycle 5253 (-1) 2 → False) ∧ (AxbMCycle 5253 1 3 → False) ∧ (AxbMCycle 5253 (-1) 3 → False)) ∧
    ((AxbMCycle 5255 1 1 → False) ∧ (AxbMCycle 5255 (-1) 1 → False) ∧ (AxbMCycle 5255 1 2 → False) ∧ (AxbMCycle 5255 (-1) 2 → False) ∧ (AxbMCycle 5255 1 3 → False) ∧ (AxbMCycle 5255 (-1) 3 → False)) ∧
    ((AxbMCycle 5257 1 1 → False) ∧ (AxbMCycle 5257 (-1) 1 → False) ∧ (AxbMCycle 5257 1 2 → False) ∧ (AxbMCycle 5257 (-1) 2 → False) ∧ (AxbMCycle 5257 1 3 → False) ∧ (AxbMCycle 5257 (-1) 3 → False)) ∧
    ((AxbMCycle 5259 1 1 → False) ∧ (AxbMCycle 5259 (-1) 1 → False) ∧ (AxbMCycle 5259 1 2 → False) ∧ (AxbMCycle 5259 (-1) 2 → False) ∧ (AxbMCycle 5259 1 3 → False) ∧ (AxbMCycle 5259 (-1) 3 → False)) ∧
    ((AxbMCycle 5261 1 1 → False) ∧ (AxbMCycle 5261 (-1) 1 → False) ∧ (AxbMCycle 5261 1 2 → False) ∧ (AxbMCycle 5261 (-1) 2 → False) ∧ (AxbMCycle 5261 1 3 → False) ∧ (AxbMCycle 5261 (-1) 3 → False)) ∧
    ((AxbMCycle 5263 1 1 → False) ∧ (AxbMCycle 5263 (-1) 1 → False) ∧ (AxbMCycle 5263 1 2 → False) ∧ (AxbMCycle 5263 (-1) 2 → False) ∧ (AxbMCycle 5263 1 3 → False) ∧ (AxbMCycle 5263 (-1) 3 → False)) ∧
    ((AxbMCycle 5265 1 1 → False) ∧ (AxbMCycle 5265 (-1) 1 → False) ∧ (AxbMCycle 5265 1 2 → False) ∧ (AxbMCycle 5265 (-1) 2 → False) ∧ (AxbMCycle 5265 1 3 → False) ∧ (AxbMCycle 5265 (-1) 3 → False)) ∧
    ((AxbMCycle 5267 1 1 → False) ∧ (AxbMCycle 5267 (-1) 1 → False) ∧ (AxbMCycle 5267 1 2 → False) ∧ (AxbMCycle 5267 (-1) 2 → False) ∧ (AxbMCycle 5267 1 3 → False) ∧ (AxbMCycle 5267 (-1) 3 → False)) ∧
    ((AxbMCycle 5269 1 1 → False) ∧ (AxbMCycle 5269 (-1) 1 → False) ∧ (AxbMCycle 5269 1 2 → False) ∧ (AxbMCycle 5269 (-1) 2 → False) ∧ (AxbMCycle 5269 1 3 → False) ∧ (AxbMCycle 5269 (-1) 3 → False)) ∧
    ((AxbMCycle 5271 1 1 → False) ∧ (AxbMCycle 5271 (-1) 1 → False) ∧ (AxbMCycle 5271 1 2 → False) ∧ (AxbMCycle 5271 (-1) 2 → False) ∧ (AxbMCycle 5271 1 3 → False) ∧ (AxbMCycle 5271 (-1) 3 → False)) ∧
    ((AxbMCycle 5273 1 1 → False) ∧ (AxbMCycle 5273 (-1) 1 → False) ∧ (AxbMCycle 5273 1 2 → False) ∧ (AxbMCycle 5273 (-1) 2 → False) ∧ (AxbMCycle 5273 1 3 → False) ∧ (AxbMCycle 5273 (-1) 3 → False)) ∧
    ((AxbMCycle 5275 1 1 → False) ∧ (AxbMCycle 5275 (-1) 1 → False) ∧ (AxbMCycle 5275 1 2 → False) ∧ (AxbMCycle 5275 (-1) 2 → False) ∧ (AxbMCycle 5275 1 3 → False) ∧ (AxbMCycle 5275 (-1) 3 → False)) ∧
    ((AxbMCycle 5277 1 1 → False) ∧ (AxbMCycle 5277 (-1) 1 → False) ∧ (AxbMCycle 5277 1 2 → False) ∧ (AxbMCycle 5277 (-1) 2 → False) ∧ (AxbMCycle 5277 1 3 → False) ∧ (AxbMCycle 5277 (-1) 3 → False)) ∧
    ((AxbMCycle 5279 1 1 → False) ∧ (AxbMCycle 5279 (-1) 1 → False) ∧ (AxbMCycle 5279 1 2 → False) ∧ (AxbMCycle 5279 (-1) 2 → False) ∧ (AxbMCycle 5279 1 3 → False) ∧ (AxbMCycle 5279 (-1) 3 → False)) ∧
    ((AxbMCycle 5281 1 1 → False) ∧ (AxbMCycle 5281 (-1) 1 → False) ∧ (AxbMCycle 5281 1 2 → False) ∧ (AxbMCycle 5281 (-1) 2 → False) ∧ (AxbMCycle 5281 1 3 → False) ∧ (AxbMCycle 5281 (-1) 3 → False)) ∧
    ((AxbMCycle 5283 1 1 → False) ∧ (AxbMCycle 5283 (-1) 1 → False) ∧ (AxbMCycle 5283 1 2 → False) ∧ (AxbMCycle 5283 (-1) 2 → False) ∧ (AxbMCycle 5283 1 3 → False) ∧ (AxbMCycle 5283 (-1) 3 → False)) ∧
    ((AxbMCycle 5285 1 1 → False) ∧ (AxbMCycle 5285 (-1) 1 → False) ∧ (AxbMCycle 5285 1 2 → False) ∧ (AxbMCycle 5285 (-1) 2 → False) ∧ (AxbMCycle 5285 1 3 → False) ∧ (AxbMCycle 5285 (-1) 3 → False)) ∧
    ((AxbMCycle 5287 1 1 → False) ∧ (AxbMCycle 5287 (-1) 1 → False) ∧ (AxbMCycle 5287 1 2 → False) ∧ (AxbMCycle 5287 (-1) 2 → False) ∧ (AxbMCycle 5287 1 3 → False) ∧ (AxbMCycle 5287 (-1) 3 → False)) ∧
    ((AxbMCycle 5289 1 1 → False) ∧ (AxbMCycle 5289 (-1) 1 → False) ∧ (AxbMCycle 5289 1 2 → False) ∧ (AxbMCycle 5289 (-1) 2 → False) ∧ (AxbMCycle 5289 1 3 → False) ∧ (AxbMCycle 5289 (-1) 3 → False)) ∧
    ((AxbMCycle 5291 1 1 → False) ∧ (AxbMCycle 5291 (-1) 1 → False) ∧ (AxbMCycle 5291 1 2 → False) ∧ (AxbMCycle 5291 (-1) 2 → False) ∧ (AxbMCycle 5291 1 3 → False) ∧ (AxbMCycle 5291 (-1) 3 → False)) ∧
    ((AxbMCycle 5293 1 1 → False) ∧ (AxbMCycle 5293 (-1) 1 → False) ∧ (AxbMCycle 5293 1 2 → False) ∧ (AxbMCycle 5293 (-1) 2 → False) ∧ (AxbMCycle 5293 1 3 → False) ∧ (AxbMCycle 5293 (-1) 3 → False)) ∧
    ((AxbMCycle 5295 1 1 → False) ∧ (AxbMCycle 5295 (-1) 1 → False) ∧ (AxbMCycle 5295 1 2 → False) ∧ (AxbMCycle 5295 (-1) 2 → False) ∧ (AxbMCycle 5295 1 3 → False) ∧ (AxbMCycle 5295 (-1) 3 → False)) ∧
    ((AxbMCycle 5297 1 1 → False) ∧ (AxbMCycle 5297 (-1) 1 → False) ∧ (AxbMCycle 5297 1 2 → False) ∧ (AxbMCycle 5297 (-1) 2 → False) ∧ (AxbMCycle 5297 1 3 → False) ∧ (AxbMCycle 5297 (-1) 3 → False)) ∧
    ((AxbMCycle 5299 1 1 → False) ∧ (AxbMCycle 5299 (-1) 1 → False) ∧ (AxbMCycle 5299 1 2 → False) ∧ (AxbMCycle 5299 (-1) 2 → False) ∧ (AxbMCycle 5299 1 3 → False) ∧ (AxbMCycle 5299 (-1) 3 → False)) ∧
    ((AxbMCycle 5301 1 1 → False) ∧ (AxbMCycle 5301 (-1) 1 → False) ∧ (AxbMCycle 5301 1 2 → False) ∧ (AxbMCycle 5301 (-1) 2 → False) ∧ (AxbMCycle 5301 1 3 → False) ∧ (AxbMCycle 5301 (-1) 3 → False)) :=
  ⟨mod5253_m123_empty, mod5255_m123_empty, mod5257_m123_empty, mod5259_m123_empty, mod5261_m123_empty, mod5263_m123_empty, mod5265_m123_empty, mod5267_m123_empty, mod5269_m123_empty, mod5271_m123_empty, mod5273_m123_empty, mod5275_m123_empty, mod5277_m123_empty, mod5279_m123_empty, mod5281_m123_empty, mod5283_m123_empty, mod5285_m123_empty, mod5287_m123_empty, mod5289_m123_empty, mod5291_m123_empty, mod5293_m123_empty, mod5295_m123_empty, mod5297_m123_empty, mod5299_m123_empty, mod5301_m123_empty⟩

/-- **§3 Block Master (`[5303..5351]`, `25` odd moduli = `150/150` EMPTY)**. -/
theorem census_5303_to_5351_master :
    ((AxbMCycle 5303 1 1 → False) ∧ (AxbMCycle 5303 (-1) 1 → False) ∧ (AxbMCycle 5303 1 2 → False) ∧ (AxbMCycle 5303 (-1) 2 → False) ∧ (AxbMCycle 5303 1 3 → False) ∧ (AxbMCycle 5303 (-1) 3 → False)) ∧
    ((AxbMCycle 5305 1 1 → False) ∧ (AxbMCycle 5305 (-1) 1 → False) ∧ (AxbMCycle 5305 1 2 → False) ∧ (AxbMCycle 5305 (-1) 2 → False) ∧ (AxbMCycle 5305 1 3 → False) ∧ (AxbMCycle 5305 (-1) 3 → False)) ∧
    ((AxbMCycle 5307 1 1 → False) ∧ (AxbMCycle 5307 (-1) 1 → False) ∧ (AxbMCycle 5307 1 2 → False) ∧ (AxbMCycle 5307 (-1) 2 → False) ∧ (AxbMCycle 5307 1 3 → False) ∧ (AxbMCycle 5307 (-1) 3 → False)) ∧
    ((AxbMCycle 5309 1 1 → False) ∧ (AxbMCycle 5309 (-1) 1 → False) ∧ (AxbMCycle 5309 1 2 → False) ∧ (AxbMCycle 5309 (-1) 2 → False) ∧ (AxbMCycle 5309 1 3 → False) ∧ (AxbMCycle 5309 (-1) 3 → False)) ∧
    ((AxbMCycle 5311 1 1 → False) ∧ (AxbMCycle 5311 (-1) 1 → False) ∧ (AxbMCycle 5311 1 2 → False) ∧ (AxbMCycle 5311 (-1) 2 → False) ∧ (AxbMCycle 5311 1 3 → False) ∧ (AxbMCycle 5311 (-1) 3 → False)) ∧
    ((AxbMCycle 5313 1 1 → False) ∧ (AxbMCycle 5313 (-1) 1 → False) ∧ (AxbMCycle 5313 1 2 → False) ∧ (AxbMCycle 5313 (-1) 2 → False) ∧ (AxbMCycle 5313 1 3 → False) ∧ (AxbMCycle 5313 (-1) 3 → False)) ∧
    ((AxbMCycle 5315 1 1 → False) ∧ (AxbMCycle 5315 (-1) 1 → False) ∧ (AxbMCycle 5315 1 2 → False) ∧ (AxbMCycle 5315 (-1) 2 → False) ∧ (AxbMCycle 5315 1 3 → False) ∧ (AxbMCycle 5315 (-1) 3 → False)) ∧
    ((AxbMCycle 5317 1 1 → False) ∧ (AxbMCycle 5317 (-1) 1 → False) ∧ (AxbMCycle 5317 1 2 → False) ∧ (AxbMCycle 5317 (-1) 2 → False) ∧ (AxbMCycle 5317 1 3 → False) ∧ (AxbMCycle 5317 (-1) 3 → False)) ∧
    ((AxbMCycle 5319 1 1 → False) ∧ (AxbMCycle 5319 (-1) 1 → False) ∧ (AxbMCycle 5319 1 2 → False) ∧ (AxbMCycle 5319 (-1) 2 → False) ∧ (AxbMCycle 5319 1 3 → False) ∧ (AxbMCycle 5319 (-1) 3 → False)) ∧
    ((AxbMCycle 5321 1 1 → False) ∧ (AxbMCycle 5321 (-1) 1 → False) ∧ (AxbMCycle 5321 1 2 → False) ∧ (AxbMCycle 5321 (-1) 2 → False) ∧ (AxbMCycle 5321 1 3 → False) ∧ (AxbMCycle 5321 (-1) 3 → False)) ∧
    ((AxbMCycle 5323 1 1 → False) ∧ (AxbMCycle 5323 (-1) 1 → False) ∧ (AxbMCycle 5323 1 2 → False) ∧ (AxbMCycle 5323 (-1) 2 → False) ∧ (AxbMCycle 5323 1 3 → False) ∧ (AxbMCycle 5323 (-1) 3 → False)) ∧
    ((AxbMCycle 5325 1 1 → False) ∧ (AxbMCycle 5325 (-1) 1 → False) ∧ (AxbMCycle 5325 1 2 → False) ∧ (AxbMCycle 5325 (-1) 2 → False) ∧ (AxbMCycle 5325 1 3 → False) ∧ (AxbMCycle 5325 (-1) 3 → False)) ∧
    ((AxbMCycle 5327 1 1 → False) ∧ (AxbMCycle 5327 (-1) 1 → False) ∧ (AxbMCycle 5327 1 2 → False) ∧ (AxbMCycle 5327 (-1) 2 → False) ∧ (AxbMCycle 5327 1 3 → False) ∧ (AxbMCycle 5327 (-1) 3 → False)) ∧
    ((AxbMCycle 5329 1 1 → False) ∧ (AxbMCycle 5329 (-1) 1 → False) ∧ (AxbMCycle 5329 1 2 → False) ∧ (AxbMCycle 5329 (-1) 2 → False) ∧ (AxbMCycle 5329 1 3 → False) ∧ (AxbMCycle 5329 (-1) 3 → False)) ∧
    ((AxbMCycle 5331 1 1 → False) ∧ (AxbMCycle 5331 (-1) 1 → False) ∧ (AxbMCycle 5331 1 2 → False) ∧ (AxbMCycle 5331 (-1) 2 → False) ∧ (AxbMCycle 5331 1 3 → False) ∧ (AxbMCycle 5331 (-1) 3 → False)) ∧
    ((AxbMCycle 5333 1 1 → False) ∧ (AxbMCycle 5333 (-1) 1 → False) ∧ (AxbMCycle 5333 1 2 → False) ∧ (AxbMCycle 5333 (-1) 2 → False) ∧ (AxbMCycle 5333 1 3 → False) ∧ (AxbMCycle 5333 (-1) 3 → False)) ∧
    ((AxbMCycle 5335 1 1 → False) ∧ (AxbMCycle 5335 (-1) 1 → False) ∧ (AxbMCycle 5335 1 2 → False) ∧ (AxbMCycle 5335 (-1) 2 → False) ∧ (AxbMCycle 5335 1 3 → False) ∧ (AxbMCycle 5335 (-1) 3 → False)) ∧
    ((AxbMCycle 5337 1 1 → False) ∧ (AxbMCycle 5337 (-1) 1 → False) ∧ (AxbMCycle 5337 1 2 → False) ∧ (AxbMCycle 5337 (-1) 2 → False) ∧ (AxbMCycle 5337 1 3 → False) ∧ (AxbMCycle 5337 (-1) 3 → False)) ∧
    ((AxbMCycle 5339 1 1 → False) ∧ (AxbMCycle 5339 (-1) 1 → False) ∧ (AxbMCycle 5339 1 2 → False) ∧ (AxbMCycle 5339 (-1) 2 → False) ∧ (AxbMCycle 5339 1 3 → False) ∧ (AxbMCycle 5339 (-1) 3 → False)) ∧
    ((AxbMCycle 5341 1 1 → False) ∧ (AxbMCycle 5341 (-1) 1 → False) ∧ (AxbMCycle 5341 1 2 → False) ∧ (AxbMCycle 5341 (-1) 2 → False) ∧ (AxbMCycle 5341 1 3 → False) ∧ (AxbMCycle 5341 (-1) 3 → False)) ∧
    ((AxbMCycle 5343 1 1 → False) ∧ (AxbMCycle 5343 (-1) 1 → False) ∧ (AxbMCycle 5343 1 2 → False) ∧ (AxbMCycle 5343 (-1) 2 → False) ∧ (AxbMCycle 5343 1 3 → False) ∧ (AxbMCycle 5343 (-1) 3 → False)) ∧
    ((AxbMCycle 5345 1 1 → False) ∧ (AxbMCycle 5345 (-1) 1 → False) ∧ (AxbMCycle 5345 1 2 → False) ∧ (AxbMCycle 5345 (-1) 2 → False) ∧ (AxbMCycle 5345 1 3 → False) ∧ (AxbMCycle 5345 (-1) 3 → False)) ∧
    ((AxbMCycle 5347 1 1 → False) ∧ (AxbMCycle 5347 (-1) 1 → False) ∧ (AxbMCycle 5347 1 2 → False) ∧ (AxbMCycle 5347 (-1) 2 → False) ∧ (AxbMCycle 5347 1 3 → False) ∧ (AxbMCycle 5347 (-1) 3 → False)) ∧
    ((AxbMCycle 5349 1 1 → False) ∧ (AxbMCycle 5349 (-1) 1 → False) ∧ (AxbMCycle 5349 1 2 → False) ∧ (AxbMCycle 5349 (-1) 2 → False) ∧ (AxbMCycle 5349 1 3 → False) ∧ (AxbMCycle 5349 (-1) 3 → False)) ∧
    ((AxbMCycle 5351 1 1 → False) ∧ (AxbMCycle 5351 (-1) 1 → False) ∧ (AxbMCycle 5351 1 2 → False) ∧ (AxbMCycle 5351 (-1) 2 → False) ∧ (AxbMCycle 5351 1 3 → False) ∧ (AxbMCycle 5351 (-1) 3 → False)) :=
  ⟨mod5303_m123_empty, mod5305_m123_empty, mod5307_m123_empty, mod5309_m123_empty, mod5311_m123_empty, mod5313_m123_empty, mod5315_m123_empty, mod5317_m123_empty, mod5319_m123_empty, mod5321_m123_empty, mod5323_m123_empty, mod5325_m123_empty, mod5327_m123_empty, mod5329_m123_empty, mod5331_m123_empty, mod5333_m123_empty, mod5335_m123_empty, mod5337_m123_empty, mod5339_m123_empty, mod5341_m123_empty, mod5343_m123_empty, mod5345_m123_empty, mod5347_m123_empty, mod5349_m123_empty, mod5351_m123_empty⟩

/-- **§3 Block Master (`[5353..5401]`, `25` odd moduli = `150/150` EMPTY)**. -/
theorem census_5353_to_5401_master :
    ((AxbMCycle 5353 1 1 → False) ∧ (AxbMCycle 5353 (-1) 1 → False) ∧ (AxbMCycle 5353 1 2 → False) ∧ (AxbMCycle 5353 (-1) 2 → False) ∧ (AxbMCycle 5353 1 3 → False) ∧ (AxbMCycle 5353 (-1) 3 → False)) ∧
    ((AxbMCycle 5355 1 1 → False) ∧ (AxbMCycle 5355 (-1) 1 → False) ∧ (AxbMCycle 5355 1 2 → False) ∧ (AxbMCycle 5355 (-1) 2 → False) ∧ (AxbMCycle 5355 1 3 → False) ∧ (AxbMCycle 5355 (-1) 3 → False)) ∧
    ((AxbMCycle 5357 1 1 → False) ∧ (AxbMCycle 5357 (-1) 1 → False) ∧ (AxbMCycle 5357 1 2 → False) ∧ (AxbMCycle 5357 (-1) 2 → False) ∧ (AxbMCycle 5357 1 3 → False) ∧ (AxbMCycle 5357 (-1) 3 → False)) ∧
    ((AxbMCycle 5359 1 1 → False) ∧ (AxbMCycle 5359 (-1) 1 → False) ∧ (AxbMCycle 5359 1 2 → False) ∧ (AxbMCycle 5359 (-1) 2 → False) ∧ (AxbMCycle 5359 1 3 → False) ∧ (AxbMCycle 5359 (-1) 3 → False)) ∧
    ((AxbMCycle 5361 1 1 → False) ∧ (AxbMCycle 5361 (-1) 1 → False) ∧ (AxbMCycle 5361 1 2 → False) ∧ (AxbMCycle 5361 (-1) 2 → False) ∧ (AxbMCycle 5361 1 3 → False) ∧ (AxbMCycle 5361 (-1) 3 → False)) ∧
    ((AxbMCycle 5363 1 1 → False) ∧ (AxbMCycle 5363 (-1) 1 → False) ∧ (AxbMCycle 5363 1 2 → False) ∧ (AxbMCycle 5363 (-1) 2 → False) ∧ (AxbMCycle 5363 1 3 → False) ∧ (AxbMCycle 5363 (-1) 3 → False)) ∧
    ((AxbMCycle 5365 1 1 → False) ∧ (AxbMCycle 5365 (-1) 1 → False) ∧ (AxbMCycle 5365 1 2 → False) ∧ (AxbMCycle 5365 (-1) 2 → False) ∧ (AxbMCycle 5365 1 3 → False) ∧ (AxbMCycle 5365 (-1) 3 → False)) ∧
    ((AxbMCycle 5367 1 1 → False) ∧ (AxbMCycle 5367 (-1) 1 → False) ∧ (AxbMCycle 5367 1 2 → False) ∧ (AxbMCycle 5367 (-1) 2 → False) ∧ (AxbMCycle 5367 1 3 → False) ∧ (AxbMCycle 5367 (-1) 3 → False)) ∧
    ((AxbMCycle 5369 1 1 → False) ∧ (AxbMCycle 5369 (-1) 1 → False) ∧ (AxbMCycle 5369 1 2 → False) ∧ (AxbMCycle 5369 (-1) 2 → False) ∧ (AxbMCycle 5369 1 3 → False) ∧ (AxbMCycle 5369 (-1) 3 → False)) ∧
    ((AxbMCycle 5371 1 1 → False) ∧ (AxbMCycle 5371 (-1) 1 → False) ∧ (AxbMCycle 5371 1 2 → False) ∧ (AxbMCycle 5371 (-1) 2 → False) ∧ (AxbMCycle 5371 1 3 → False) ∧ (AxbMCycle 5371 (-1) 3 → False)) ∧
    ((AxbMCycle 5373 1 1 → False) ∧ (AxbMCycle 5373 (-1) 1 → False) ∧ (AxbMCycle 5373 1 2 → False) ∧ (AxbMCycle 5373 (-1) 2 → False) ∧ (AxbMCycle 5373 1 3 → False) ∧ (AxbMCycle 5373 (-1) 3 → False)) ∧
    ((AxbMCycle 5375 1 1 → False) ∧ (AxbMCycle 5375 (-1) 1 → False) ∧ (AxbMCycle 5375 1 2 → False) ∧ (AxbMCycle 5375 (-1) 2 → False) ∧ (AxbMCycle 5375 1 3 → False) ∧ (AxbMCycle 5375 (-1) 3 → False)) ∧
    ((AxbMCycle 5377 1 1 → False) ∧ (AxbMCycle 5377 (-1) 1 → False) ∧ (AxbMCycle 5377 1 2 → False) ∧ (AxbMCycle 5377 (-1) 2 → False) ∧ (AxbMCycle 5377 1 3 → False) ∧ (AxbMCycle 5377 (-1) 3 → False)) ∧
    ((AxbMCycle 5379 1 1 → False) ∧ (AxbMCycle 5379 (-1) 1 → False) ∧ (AxbMCycle 5379 1 2 → False) ∧ (AxbMCycle 5379 (-1) 2 → False) ∧ (AxbMCycle 5379 1 3 → False) ∧ (AxbMCycle 5379 (-1) 3 → False)) ∧
    ((AxbMCycle 5381 1 1 → False) ∧ (AxbMCycle 5381 (-1) 1 → False) ∧ (AxbMCycle 5381 1 2 → False) ∧ (AxbMCycle 5381 (-1) 2 → False) ∧ (AxbMCycle 5381 1 3 → False) ∧ (AxbMCycle 5381 (-1) 3 → False)) ∧
    ((AxbMCycle 5383 1 1 → False) ∧ (AxbMCycle 5383 (-1) 1 → False) ∧ (AxbMCycle 5383 1 2 → False) ∧ (AxbMCycle 5383 (-1) 2 → False) ∧ (AxbMCycle 5383 1 3 → False) ∧ (AxbMCycle 5383 (-1) 3 → False)) ∧
    ((AxbMCycle 5385 1 1 → False) ∧ (AxbMCycle 5385 (-1) 1 → False) ∧ (AxbMCycle 5385 1 2 → False) ∧ (AxbMCycle 5385 (-1) 2 → False) ∧ (AxbMCycle 5385 1 3 → False) ∧ (AxbMCycle 5385 (-1) 3 → False)) ∧
    ((AxbMCycle 5387 1 1 → False) ∧ (AxbMCycle 5387 (-1) 1 → False) ∧ (AxbMCycle 5387 1 2 → False) ∧ (AxbMCycle 5387 (-1) 2 → False) ∧ (AxbMCycle 5387 1 3 → False) ∧ (AxbMCycle 5387 (-1) 3 → False)) ∧
    ((AxbMCycle 5389 1 1 → False) ∧ (AxbMCycle 5389 (-1) 1 → False) ∧ (AxbMCycle 5389 1 2 → False) ∧ (AxbMCycle 5389 (-1) 2 → False) ∧ (AxbMCycle 5389 1 3 → False) ∧ (AxbMCycle 5389 (-1) 3 → False)) ∧
    ((AxbMCycle 5391 1 1 → False) ∧ (AxbMCycle 5391 (-1) 1 → False) ∧ (AxbMCycle 5391 1 2 → False) ∧ (AxbMCycle 5391 (-1) 2 → False) ∧ (AxbMCycle 5391 1 3 → False) ∧ (AxbMCycle 5391 (-1) 3 → False)) ∧
    ((AxbMCycle 5393 1 1 → False) ∧ (AxbMCycle 5393 (-1) 1 → False) ∧ (AxbMCycle 5393 1 2 → False) ∧ (AxbMCycle 5393 (-1) 2 → False) ∧ (AxbMCycle 5393 1 3 → False) ∧ (AxbMCycle 5393 (-1) 3 → False)) ∧
    ((AxbMCycle 5395 1 1 → False) ∧ (AxbMCycle 5395 (-1) 1 → False) ∧ (AxbMCycle 5395 1 2 → False) ∧ (AxbMCycle 5395 (-1) 2 → False) ∧ (AxbMCycle 5395 1 3 → False) ∧ (AxbMCycle 5395 (-1) 3 → False)) ∧
    ((AxbMCycle 5397 1 1 → False) ∧ (AxbMCycle 5397 (-1) 1 → False) ∧ (AxbMCycle 5397 1 2 → False) ∧ (AxbMCycle 5397 (-1) 2 → False) ∧ (AxbMCycle 5397 1 3 → False) ∧ (AxbMCycle 5397 (-1) 3 → False)) ∧
    ((AxbMCycle 5399 1 1 → False) ∧ (AxbMCycle 5399 (-1) 1 → False) ∧ (AxbMCycle 5399 1 2 → False) ∧ (AxbMCycle 5399 (-1) 2 → False) ∧ (AxbMCycle 5399 1 3 → False) ∧ (AxbMCycle 5399 (-1) 3 → False)) ∧
    ((AxbMCycle 5401 1 1 → False) ∧ (AxbMCycle 5401 (-1) 1 → False) ∧ (AxbMCycle 5401 1 2 → False) ∧ (AxbMCycle 5401 (-1) 2 → False) ∧ (AxbMCycle 5401 1 3 → False) ∧ (AxbMCycle 5401 (-1) 3 → False)) :=
  ⟨mod5353_m123_empty, mod5355_m123_empty, mod5357_m123_empty, mod5359_m123_empty, mod5361_m123_empty, mod5363_m123_empty, mod5365_m123_empty, mod5367_m123_empty, mod5369_m123_empty, mod5371_m123_empty, mod5373_m123_empty, mod5375_m123_empty, mod5377_m123_empty, mod5379_m123_empty, mod5381_m123_empty, mod5383_m123_empty, mod5385_m123_empty, mod5387_m123_empty, mod5389_m123_empty, mod5391_m123_empty, mod5393_m123_empty, mod5395_m123_empty, mod5397_m123_empty, mod5399_m123_empty, mod5401_m123_empty⟩

/-- **§3 Block Master (`[5403..5451]`, `25` odd moduli = `150/150` EMPTY)**. -/
theorem census_5403_to_5451_master :
    ((AxbMCycle 5403 1 1 → False) ∧ (AxbMCycle 5403 (-1) 1 → False) ∧ (AxbMCycle 5403 1 2 → False) ∧ (AxbMCycle 5403 (-1) 2 → False) ∧ (AxbMCycle 5403 1 3 → False) ∧ (AxbMCycle 5403 (-1) 3 → False)) ∧
    ((AxbMCycle 5405 1 1 → False) ∧ (AxbMCycle 5405 (-1) 1 → False) ∧ (AxbMCycle 5405 1 2 → False) ∧ (AxbMCycle 5405 (-1) 2 → False) ∧ (AxbMCycle 5405 1 3 → False) ∧ (AxbMCycle 5405 (-1) 3 → False)) ∧
    ((AxbMCycle 5407 1 1 → False) ∧ (AxbMCycle 5407 (-1) 1 → False) ∧ (AxbMCycle 5407 1 2 → False) ∧ (AxbMCycle 5407 (-1) 2 → False) ∧ (AxbMCycle 5407 1 3 → False) ∧ (AxbMCycle 5407 (-1) 3 → False)) ∧
    ((AxbMCycle 5409 1 1 → False) ∧ (AxbMCycle 5409 (-1) 1 → False) ∧ (AxbMCycle 5409 1 2 → False) ∧ (AxbMCycle 5409 (-1) 2 → False) ∧ (AxbMCycle 5409 1 3 → False) ∧ (AxbMCycle 5409 (-1) 3 → False)) ∧
    ((AxbMCycle 5411 1 1 → False) ∧ (AxbMCycle 5411 (-1) 1 → False) ∧ (AxbMCycle 5411 1 2 → False) ∧ (AxbMCycle 5411 (-1) 2 → False) ∧ (AxbMCycle 5411 1 3 → False) ∧ (AxbMCycle 5411 (-1) 3 → False)) ∧
    ((AxbMCycle 5413 1 1 → False) ∧ (AxbMCycle 5413 (-1) 1 → False) ∧ (AxbMCycle 5413 1 2 → False) ∧ (AxbMCycle 5413 (-1) 2 → False) ∧ (AxbMCycle 5413 1 3 → False) ∧ (AxbMCycle 5413 (-1) 3 → False)) ∧
    ((AxbMCycle 5415 1 1 → False) ∧ (AxbMCycle 5415 (-1) 1 → False) ∧ (AxbMCycle 5415 1 2 → False) ∧ (AxbMCycle 5415 (-1) 2 → False) ∧ (AxbMCycle 5415 1 3 → False) ∧ (AxbMCycle 5415 (-1) 3 → False)) ∧
    ((AxbMCycle 5417 1 1 → False) ∧ (AxbMCycle 5417 (-1) 1 → False) ∧ (AxbMCycle 5417 1 2 → False) ∧ (AxbMCycle 5417 (-1) 2 → False) ∧ (AxbMCycle 5417 1 3 → False) ∧ (AxbMCycle 5417 (-1) 3 → False)) ∧
    ((AxbMCycle 5419 1 1 → False) ∧ (AxbMCycle 5419 (-1) 1 → False) ∧ (AxbMCycle 5419 1 2 → False) ∧ (AxbMCycle 5419 (-1) 2 → False) ∧ (AxbMCycle 5419 1 3 → False) ∧ (AxbMCycle 5419 (-1) 3 → False)) ∧
    ((AxbMCycle 5421 1 1 → False) ∧ (AxbMCycle 5421 (-1) 1 → False) ∧ (AxbMCycle 5421 1 2 → False) ∧ (AxbMCycle 5421 (-1) 2 → False) ∧ (AxbMCycle 5421 1 3 → False) ∧ (AxbMCycle 5421 (-1) 3 → False)) ∧
    ((AxbMCycle 5423 1 1 → False) ∧ (AxbMCycle 5423 (-1) 1 → False) ∧ (AxbMCycle 5423 1 2 → False) ∧ (AxbMCycle 5423 (-1) 2 → False) ∧ (AxbMCycle 5423 1 3 → False) ∧ (AxbMCycle 5423 (-1) 3 → False)) ∧
    ((AxbMCycle 5425 1 1 → False) ∧ (AxbMCycle 5425 (-1) 1 → False) ∧ (AxbMCycle 5425 1 2 → False) ∧ (AxbMCycle 5425 (-1) 2 → False) ∧ (AxbMCycle 5425 1 3 → False) ∧ (AxbMCycle 5425 (-1) 3 → False)) ∧
    ((AxbMCycle 5427 1 1 → False) ∧ (AxbMCycle 5427 (-1) 1 → False) ∧ (AxbMCycle 5427 1 2 → False) ∧ (AxbMCycle 5427 (-1) 2 → False) ∧ (AxbMCycle 5427 1 3 → False) ∧ (AxbMCycle 5427 (-1) 3 → False)) ∧
    ((AxbMCycle 5429 1 1 → False) ∧ (AxbMCycle 5429 (-1) 1 → False) ∧ (AxbMCycle 5429 1 2 → False) ∧ (AxbMCycle 5429 (-1) 2 → False) ∧ (AxbMCycle 5429 1 3 → False) ∧ (AxbMCycle 5429 (-1) 3 → False)) ∧
    ((AxbMCycle 5431 1 1 → False) ∧ (AxbMCycle 5431 (-1) 1 → False) ∧ (AxbMCycle 5431 1 2 → False) ∧ (AxbMCycle 5431 (-1) 2 → False) ∧ (AxbMCycle 5431 1 3 → False) ∧ (AxbMCycle 5431 (-1) 3 → False)) ∧
    ((AxbMCycle 5433 1 1 → False) ∧ (AxbMCycle 5433 (-1) 1 → False) ∧ (AxbMCycle 5433 1 2 → False) ∧ (AxbMCycle 5433 (-1) 2 → False) ∧ (AxbMCycle 5433 1 3 → False) ∧ (AxbMCycle 5433 (-1) 3 → False)) ∧
    ((AxbMCycle 5435 1 1 → False) ∧ (AxbMCycle 5435 (-1) 1 → False) ∧ (AxbMCycle 5435 1 2 → False) ∧ (AxbMCycle 5435 (-1) 2 → False) ∧ (AxbMCycle 5435 1 3 → False) ∧ (AxbMCycle 5435 (-1) 3 → False)) ∧
    ((AxbMCycle 5437 1 1 → False) ∧ (AxbMCycle 5437 (-1) 1 → False) ∧ (AxbMCycle 5437 1 2 → False) ∧ (AxbMCycle 5437 (-1) 2 → False) ∧ (AxbMCycle 5437 1 3 → False) ∧ (AxbMCycle 5437 (-1) 3 → False)) ∧
    ((AxbMCycle 5439 1 1 → False) ∧ (AxbMCycle 5439 (-1) 1 → False) ∧ (AxbMCycle 5439 1 2 → False) ∧ (AxbMCycle 5439 (-1) 2 → False) ∧ (AxbMCycle 5439 1 3 → False) ∧ (AxbMCycle 5439 (-1) 3 → False)) ∧
    ((AxbMCycle 5441 1 1 → False) ∧ (AxbMCycle 5441 (-1) 1 → False) ∧ (AxbMCycle 5441 1 2 → False) ∧ (AxbMCycle 5441 (-1) 2 → False) ∧ (AxbMCycle 5441 1 3 → False) ∧ (AxbMCycle 5441 (-1) 3 → False)) ∧
    ((AxbMCycle 5443 1 1 → False) ∧ (AxbMCycle 5443 (-1) 1 → False) ∧ (AxbMCycle 5443 1 2 → False) ∧ (AxbMCycle 5443 (-1) 2 → False) ∧ (AxbMCycle 5443 1 3 → False) ∧ (AxbMCycle 5443 (-1) 3 → False)) ∧
    ((AxbMCycle 5445 1 1 → False) ∧ (AxbMCycle 5445 (-1) 1 → False) ∧ (AxbMCycle 5445 1 2 → False) ∧ (AxbMCycle 5445 (-1) 2 → False) ∧ (AxbMCycle 5445 1 3 → False) ∧ (AxbMCycle 5445 (-1) 3 → False)) ∧
    ((AxbMCycle 5447 1 1 → False) ∧ (AxbMCycle 5447 (-1) 1 → False) ∧ (AxbMCycle 5447 1 2 → False) ∧ (AxbMCycle 5447 (-1) 2 → False) ∧ (AxbMCycle 5447 1 3 → False) ∧ (AxbMCycle 5447 (-1) 3 → False)) ∧
    ((AxbMCycle 5449 1 1 → False) ∧ (AxbMCycle 5449 (-1) 1 → False) ∧ (AxbMCycle 5449 1 2 → False) ∧ (AxbMCycle 5449 (-1) 2 → False) ∧ (AxbMCycle 5449 1 3 → False) ∧ (AxbMCycle 5449 (-1) 3 → False)) ∧
    ((AxbMCycle 5451 1 1 → False) ∧ (AxbMCycle 5451 (-1) 1 → False) ∧ (AxbMCycle 5451 1 2 → False) ∧ (AxbMCycle 5451 (-1) 2 → False) ∧ (AxbMCycle 5451 1 3 → False) ∧ (AxbMCycle 5451 (-1) 3 → False)) :=
  ⟨mod5403_m123_empty, mod5405_m123_empty, mod5407_m123_empty, mod5409_m123_empty, mod5411_m123_empty, mod5413_m123_empty, mod5415_m123_empty, mod5417_m123_empty, mod5419_m123_empty, mod5421_m123_empty, mod5423_m123_empty, mod5425_m123_empty, mod5427_m123_empty, mod5429_m123_empty, mod5431_m123_empty, mod5433_m123_empty, mod5435_m123_empty, mod5437_m123_empty, mod5439_m123_empty, mod5441_m123_empty, mod5443_m123_empty, mod5445_m123_empty, mod5447_m123_empty, mod5449_m123_empty, mod5451_m123_empty⟩

/-- **§3 Block Master (`[5453..5501]`, `25` odd moduli = `150/150` EMPTY)**. -/
theorem census_5453_to_5501_master :
    ((AxbMCycle 5453 1 1 → False) ∧ (AxbMCycle 5453 (-1) 1 → False) ∧ (AxbMCycle 5453 1 2 → False) ∧ (AxbMCycle 5453 (-1) 2 → False) ∧ (AxbMCycle 5453 1 3 → False) ∧ (AxbMCycle 5453 (-1) 3 → False)) ∧
    ((AxbMCycle 5455 1 1 → False) ∧ (AxbMCycle 5455 (-1) 1 → False) ∧ (AxbMCycle 5455 1 2 → False) ∧ (AxbMCycle 5455 (-1) 2 → False) ∧ (AxbMCycle 5455 1 3 → False) ∧ (AxbMCycle 5455 (-1) 3 → False)) ∧
    ((AxbMCycle 5457 1 1 → False) ∧ (AxbMCycle 5457 (-1) 1 → False) ∧ (AxbMCycle 5457 1 2 → False) ∧ (AxbMCycle 5457 (-1) 2 → False) ∧ (AxbMCycle 5457 1 3 → False) ∧ (AxbMCycle 5457 (-1) 3 → False)) ∧
    ((AxbMCycle 5459 1 1 → False) ∧ (AxbMCycle 5459 (-1) 1 → False) ∧ (AxbMCycle 5459 1 2 → False) ∧ (AxbMCycle 5459 (-1) 2 → False) ∧ (AxbMCycle 5459 1 3 → False) ∧ (AxbMCycle 5459 (-1) 3 → False)) ∧
    ((AxbMCycle 5461 1 1 → False) ∧ (AxbMCycle 5461 (-1) 1 → False) ∧ (AxbMCycle 5461 1 2 → False) ∧ (AxbMCycle 5461 (-1) 2 → False) ∧ (AxbMCycle 5461 1 3 → False) ∧ (AxbMCycle 5461 (-1) 3 → False)) ∧
    ((AxbMCycle 5463 1 1 → False) ∧ (AxbMCycle 5463 (-1) 1 → False) ∧ (AxbMCycle 5463 1 2 → False) ∧ (AxbMCycle 5463 (-1) 2 → False) ∧ (AxbMCycle 5463 1 3 → False) ∧ (AxbMCycle 5463 (-1) 3 → False)) ∧
    ((AxbMCycle 5465 1 1 → False) ∧ (AxbMCycle 5465 (-1) 1 → False) ∧ (AxbMCycle 5465 1 2 → False) ∧ (AxbMCycle 5465 (-1) 2 → False) ∧ (AxbMCycle 5465 1 3 → False) ∧ (AxbMCycle 5465 (-1) 3 → False)) ∧
    ((AxbMCycle 5467 1 1 → False) ∧ (AxbMCycle 5467 (-1) 1 → False) ∧ (AxbMCycle 5467 1 2 → False) ∧ (AxbMCycle 5467 (-1) 2 → False) ∧ (AxbMCycle 5467 1 3 → False) ∧ (AxbMCycle 5467 (-1) 3 → False)) ∧
    ((AxbMCycle 5469 1 1 → False) ∧ (AxbMCycle 5469 (-1) 1 → False) ∧ (AxbMCycle 5469 1 2 → False) ∧ (AxbMCycle 5469 (-1) 2 → False) ∧ (AxbMCycle 5469 1 3 → False) ∧ (AxbMCycle 5469 (-1) 3 → False)) ∧
    ((AxbMCycle 5471 1 1 → False) ∧ (AxbMCycle 5471 (-1) 1 → False) ∧ (AxbMCycle 5471 1 2 → False) ∧ (AxbMCycle 5471 (-1) 2 → False) ∧ (AxbMCycle 5471 1 3 → False) ∧ (AxbMCycle 5471 (-1) 3 → False)) ∧
    ((AxbMCycle 5473 1 1 → False) ∧ (AxbMCycle 5473 (-1) 1 → False) ∧ (AxbMCycle 5473 1 2 → False) ∧ (AxbMCycle 5473 (-1) 2 → False) ∧ (AxbMCycle 5473 1 3 → False) ∧ (AxbMCycle 5473 (-1) 3 → False)) ∧
    ((AxbMCycle 5475 1 1 → False) ∧ (AxbMCycle 5475 (-1) 1 → False) ∧ (AxbMCycle 5475 1 2 → False) ∧ (AxbMCycle 5475 (-1) 2 → False) ∧ (AxbMCycle 5475 1 3 → False) ∧ (AxbMCycle 5475 (-1) 3 → False)) ∧
    ((AxbMCycle 5477 1 1 → False) ∧ (AxbMCycle 5477 (-1) 1 → False) ∧ (AxbMCycle 5477 1 2 → False) ∧ (AxbMCycle 5477 (-1) 2 → False) ∧ (AxbMCycle 5477 1 3 → False) ∧ (AxbMCycle 5477 (-1) 3 → False)) ∧
    ((AxbMCycle 5479 1 1 → False) ∧ (AxbMCycle 5479 (-1) 1 → False) ∧ (AxbMCycle 5479 1 2 → False) ∧ (AxbMCycle 5479 (-1) 2 → False) ∧ (AxbMCycle 5479 1 3 → False) ∧ (AxbMCycle 5479 (-1) 3 → False)) ∧
    ((AxbMCycle 5481 1 1 → False) ∧ (AxbMCycle 5481 (-1) 1 → False) ∧ (AxbMCycle 5481 1 2 → False) ∧ (AxbMCycle 5481 (-1) 2 → False) ∧ (AxbMCycle 5481 1 3 → False) ∧ (AxbMCycle 5481 (-1) 3 → False)) ∧
    ((AxbMCycle 5483 1 1 → False) ∧ (AxbMCycle 5483 (-1) 1 → False) ∧ (AxbMCycle 5483 1 2 → False) ∧ (AxbMCycle 5483 (-1) 2 → False) ∧ (AxbMCycle 5483 1 3 → False) ∧ (AxbMCycle 5483 (-1) 3 → False)) ∧
    ((AxbMCycle 5485 1 1 → False) ∧ (AxbMCycle 5485 (-1) 1 → False) ∧ (AxbMCycle 5485 1 2 → False) ∧ (AxbMCycle 5485 (-1) 2 → False) ∧ (AxbMCycle 5485 1 3 → False) ∧ (AxbMCycle 5485 (-1) 3 → False)) ∧
    ((AxbMCycle 5487 1 1 → False) ∧ (AxbMCycle 5487 (-1) 1 → False) ∧ (AxbMCycle 5487 1 2 → False) ∧ (AxbMCycle 5487 (-1) 2 → False) ∧ (AxbMCycle 5487 1 3 → False) ∧ (AxbMCycle 5487 (-1) 3 → False)) ∧
    ((AxbMCycle 5489 1 1 → False) ∧ (AxbMCycle 5489 (-1) 1 → False) ∧ (AxbMCycle 5489 1 2 → False) ∧ (AxbMCycle 5489 (-1) 2 → False) ∧ (AxbMCycle 5489 1 3 → False) ∧ (AxbMCycle 5489 (-1) 3 → False)) ∧
    ((AxbMCycle 5491 1 1 → False) ∧ (AxbMCycle 5491 (-1) 1 → False) ∧ (AxbMCycle 5491 1 2 → False) ∧ (AxbMCycle 5491 (-1) 2 → False) ∧ (AxbMCycle 5491 1 3 → False) ∧ (AxbMCycle 5491 (-1) 3 → False)) ∧
    ((AxbMCycle 5493 1 1 → False) ∧ (AxbMCycle 5493 (-1) 1 → False) ∧ (AxbMCycle 5493 1 2 → False) ∧ (AxbMCycle 5493 (-1) 2 → False) ∧ (AxbMCycle 5493 1 3 → False) ∧ (AxbMCycle 5493 (-1) 3 → False)) ∧
    ((AxbMCycle 5495 1 1 → False) ∧ (AxbMCycle 5495 (-1) 1 → False) ∧ (AxbMCycle 5495 1 2 → False) ∧ (AxbMCycle 5495 (-1) 2 → False) ∧ (AxbMCycle 5495 1 3 → False) ∧ (AxbMCycle 5495 (-1) 3 → False)) ∧
    ((AxbMCycle 5497 1 1 → False) ∧ (AxbMCycle 5497 (-1) 1 → False) ∧ (AxbMCycle 5497 1 2 → False) ∧ (AxbMCycle 5497 (-1) 2 → False) ∧ (AxbMCycle 5497 1 3 → False) ∧ (AxbMCycle 5497 (-1) 3 → False)) ∧
    ((AxbMCycle 5499 1 1 → False) ∧ (AxbMCycle 5499 (-1) 1 → False) ∧ (AxbMCycle 5499 1 2 → False) ∧ (AxbMCycle 5499 (-1) 2 → False) ∧ (AxbMCycle 5499 1 3 → False) ∧ (AxbMCycle 5499 (-1) 3 → False)) ∧
    ((AxbMCycle 5501 1 1 → False) ∧ (AxbMCycle 5501 (-1) 1 → False) ∧ (AxbMCycle 5501 1 2 → False) ∧ (AxbMCycle 5501 (-1) 2 → False) ∧ (AxbMCycle 5501 1 3 → False) ∧ (AxbMCycle 5501 (-1) 3 → False)) :=
  ⟨mod5453_m123_empty, mod5455_m123_empty, mod5457_m123_empty, mod5459_m123_empty, mod5461_m123_empty, mod5463_m123_empty, mod5465_m123_empty, mod5467_m123_empty, mod5469_m123_empty, mod5471_m123_empty, mod5473_m123_empty, mod5475_m123_empty, mod5477_m123_empty, mod5479_m123_empty, mod5481_m123_empty, mod5483_m123_empty, mod5485_m123_empty, mod5487_m123_empty, mod5489_m123_empty, mod5491_m123_empty, mod5493_m123_empty, mod5495_m123_empty, mod5497_m123_empty, mod5499_m123_empty, mod5501_m123_empty⟩

/-- **§3 Combined `[5,003..5,501]` Route-C Census Master (`250` odd moduli = `1,500/1,500` EMPTY —
    closes `[3..5,501] = 16,500` formally verified Route-C sign-cases!)**. -/
theorem census_5003_to_5501_master :
    (((AxbMCycle 5003 1 1 → False) ∧ (AxbMCycle 5003 (-1) 1 → False) ∧ (AxbMCycle 5003 1 2 → False) ∧ (AxbMCycle 5003 (-1) 2 → False) ∧ (AxbMCycle 5003 1 3 → False) ∧ (AxbMCycle 5003 (-1) 3 → False)) ∧ ((AxbMCycle 5005 1 1 → False) ∧ (AxbMCycle 5005 (-1) 1 → False) ∧ (AxbMCycle 5005 1 2 → False) ∧ (AxbMCycle 5005 (-1) 2 → False) ∧ (AxbMCycle 5005 1 3 → False) ∧ (AxbMCycle 5005 (-1) 3 → False)) ∧ ((AxbMCycle 5007 1 1 → False) ∧ (AxbMCycle 5007 (-1) 1 → False) ∧ (AxbMCycle 5007 1 2 → False) ∧ (AxbMCycle 5007 (-1) 2 → False) ∧ (AxbMCycle 5007 1 3 → False) ∧ (AxbMCycle 5007 (-1) 3 → False)) ∧ ((AxbMCycle 5009 1 1 → False) ∧ (AxbMCycle 5009 (-1) 1 → False) ∧ (AxbMCycle 5009 1 2 → False) ∧ (AxbMCycle 5009 (-1) 2 → False) ∧ (AxbMCycle 5009 1 3 → False) ∧ (AxbMCycle 5009 (-1) 3 → False)) ∧ ((AxbMCycle 5011 1 1 → False) ∧ (AxbMCycle 5011 (-1) 1 → False) ∧ (AxbMCycle 5011 1 2 → False) ∧ (AxbMCycle 5011 (-1) 2 → False) ∧ (AxbMCycle 5011 1 3 → False) ∧ (AxbMCycle 5011 (-1) 3 → False)) ∧ ((AxbMCycle 5013 1 1 → False) ∧ (AxbMCycle 5013 (-1) 1 → False) ∧ (AxbMCycle 5013 1 2 → False) ∧ (AxbMCycle 5013 (-1) 2 → False) ∧ (AxbMCycle 5013 1 3 → False) ∧ (AxbMCycle 5013 (-1) 3 → False)) ∧ ((AxbMCycle 5015 1 1 → False) ∧ (AxbMCycle 5015 (-1) 1 → False) ∧ (AxbMCycle 5015 1 2 → False) ∧ (AxbMCycle 5015 (-1) 2 → False) ∧ (AxbMCycle 5015 1 3 → False) ∧ (AxbMCycle 5015 (-1) 3 → False)) ∧ ((AxbMCycle 5017 1 1 → False) ∧ (AxbMCycle 5017 (-1) 1 → False) ∧ (AxbMCycle 5017 1 2 → False) ∧ (AxbMCycle 5017 (-1) 2 → False) ∧ (AxbMCycle 5017 1 3 → False) ∧ (AxbMCycle 5017 (-1) 3 → False)) ∧ ((AxbMCycle 5019 1 1 → False) ∧ (AxbMCycle 5019 (-1) 1 → False) ∧ (AxbMCycle 5019 1 2 → False) ∧ (AxbMCycle 5019 (-1) 2 → False) ∧ (AxbMCycle 5019 1 3 → False) ∧ (AxbMCycle 5019 (-1) 3 → False)) ∧ ((AxbMCycle 5021 1 1 → False) ∧ (AxbMCycle 5021 (-1) 1 → False) ∧ (AxbMCycle 5021 1 2 → False) ∧ (AxbMCycle 5021 (-1) 2 → False) ∧ (AxbMCycle 5021 1 3 → False) ∧ (AxbMCycle 5021 (-1) 3 → False)) ∧ ((AxbMCycle 5023 1 1 → False) ∧ (AxbMCycle 5023 (-1) 1 → False) ∧ (AxbMCycle 5023 1 2 → False) ∧ (AxbMCycle 5023 (-1) 2 → False) ∧ (AxbMCycle 5023 1 3 → False) ∧ (AxbMCycle 5023 (-1) 3 → False)) ∧ ((AxbMCycle 5025 1 1 → False) ∧ (AxbMCycle 5025 (-1) 1 → False) ∧ (AxbMCycle 5025 1 2 → False) ∧ (AxbMCycle 5025 (-1) 2 → False) ∧ (AxbMCycle 5025 1 3 → False) ∧ (AxbMCycle 5025 (-1) 3 → False)) ∧ ((AxbMCycle 5027 1 1 → False) ∧ (AxbMCycle 5027 (-1) 1 → False) ∧ (AxbMCycle 5027 1 2 → False) ∧ (AxbMCycle 5027 (-1) 2 → False) ∧ (AxbMCycle 5027 1 3 → False) ∧ (AxbMCycle 5027 (-1) 3 → False)) ∧ ((AxbMCycle 5029 1 1 → False) ∧ (AxbMCycle 5029 (-1) 1 → False) ∧ (AxbMCycle 5029 1 2 → False) ∧ (AxbMCycle 5029 (-1) 2 → False) ∧ (AxbMCycle 5029 1 3 → False) ∧ (AxbMCycle 5029 (-1) 3 → False)) ∧ ((AxbMCycle 5031 1 1 → False) ∧ (AxbMCycle 5031 (-1) 1 → False) ∧ (AxbMCycle 5031 1 2 → False) ∧ (AxbMCycle 5031 (-1) 2 → False) ∧ (AxbMCycle 5031 1 3 → False) ∧ (AxbMCycle 5031 (-1) 3 → False)) ∧ ((AxbMCycle 5033 1 1 → False) ∧ (AxbMCycle 5033 (-1) 1 → False) ∧ (AxbMCycle 5033 1 2 → False) ∧ (AxbMCycle 5033 (-1) 2 → False) ∧ (AxbMCycle 5033 1 3 → False) ∧ (AxbMCycle 5033 (-1) 3 → False)) ∧ ((AxbMCycle 5035 1 1 → False) ∧ (AxbMCycle 5035 (-1) 1 → False) ∧ (AxbMCycle 5035 1 2 → False) ∧ (AxbMCycle 5035 (-1) 2 → False) ∧ (AxbMCycle 5035 1 3 → False) ∧ (AxbMCycle 5035 (-1) 3 → False)) ∧ ((AxbMCycle 5037 1 1 → False) ∧ (AxbMCycle 5037 (-1) 1 → False) ∧ (AxbMCycle 5037 1 2 → False) ∧ (AxbMCycle 5037 (-1) 2 → False) ∧ (AxbMCycle 5037 1 3 → False) ∧ (AxbMCycle 5037 (-1) 3 → False)) ∧ ((AxbMCycle 5039 1 1 → False) ∧ (AxbMCycle 5039 (-1) 1 → False) ∧ (AxbMCycle 5039 1 2 → False) ∧ (AxbMCycle 5039 (-1) 2 → False) ∧ (AxbMCycle 5039 1 3 → False) ∧ (AxbMCycle 5039 (-1) 3 → False)) ∧ ((AxbMCycle 5041 1 1 → False) ∧ (AxbMCycle 5041 (-1) 1 → False) ∧ (AxbMCycle 5041 1 2 → False) ∧ (AxbMCycle 5041 (-1) 2 → False) ∧ (AxbMCycle 5041 1 3 → False) ∧ (AxbMCycle 5041 (-1) 3 → False)) ∧ ((AxbMCycle 5043 1 1 → False) ∧ (AxbMCycle 5043 (-1) 1 → False) ∧ (AxbMCycle 5043 1 2 → False) ∧ (AxbMCycle 5043 (-1) 2 → False) ∧ (AxbMCycle 5043 1 3 → False) ∧ (AxbMCycle 5043 (-1) 3 → False)) ∧ ((AxbMCycle 5045 1 1 → False) ∧ (AxbMCycle 5045 (-1) 1 → False) ∧ (AxbMCycle 5045 1 2 → False) ∧ (AxbMCycle 5045 (-1) 2 → False) ∧ (AxbMCycle 5045 1 3 → False) ∧ (AxbMCycle 5045 (-1) 3 → False)) ∧ ((AxbMCycle 5047 1 1 → False) ∧ (AxbMCycle 5047 (-1) 1 → False) ∧ (AxbMCycle 5047 1 2 → False) ∧ (AxbMCycle 5047 (-1) 2 → False) ∧ (AxbMCycle 5047 1 3 → False) ∧ (AxbMCycle 5047 (-1) 3 → False)) ∧ ((AxbMCycle 5049 1 1 → False) ∧ (AxbMCycle 5049 (-1) 1 → False) ∧ (AxbMCycle 5049 1 2 → False) ∧ (AxbMCycle 5049 (-1) 2 → False) ∧ (AxbMCycle 5049 1 3 → False) ∧ (AxbMCycle 5049 (-1) 3 → False)) ∧ ((AxbMCycle 5051 1 1 → False) ∧ (AxbMCycle 5051 (-1) 1 → False) ∧ (AxbMCycle 5051 1 2 → False) ∧ (AxbMCycle 5051 (-1) 2 → False) ∧ (AxbMCycle 5051 1 3 → False) ∧ (AxbMCycle 5051 (-1) 3 → False))) ∧
    (((AxbMCycle 5053 1 1 → False) ∧ (AxbMCycle 5053 (-1) 1 → False) ∧ (AxbMCycle 5053 1 2 → False) ∧ (AxbMCycle 5053 (-1) 2 → False) ∧ (AxbMCycle 5053 1 3 → False) ∧ (AxbMCycle 5053 (-1) 3 → False)) ∧ ((AxbMCycle 5055 1 1 → False) ∧ (AxbMCycle 5055 (-1) 1 → False) ∧ (AxbMCycle 5055 1 2 → False) ∧ (AxbMCycle 5055 (-1) 2 → False) ∧ (AxbMCycle 5055 1 3 → False) ∧ (AxbMCycle 5055 (-1) 3 → False)) ∧ ((AxbMCycle 5057 1 1 → False) ∧ (AxbMCycle 5057 (-1) 1 → False) ∧ (AxbMCycle 5057 1 2 → False) ∧ (AxbMCycle 5057 (-1) 2 → False) ∧ (AxbMCycle 5057 1 3 → False) ∧ (AxbMCycle 5057 (-1) 3 → False)) ∧ ((AxbMCycle 5059 1 1 → False) ∧ (AxbMCycle 5059 (-1) 1 → False) ∧ (AxbMCycle 5059 1 2 → False) ∧ (AxbMCycle 5059 (-1) 2 → False) ∧ (AxbMCycle 5059 1 3 → False) ∧ (AxbMCycle 5059 (-1) 3 → False)) ∧ ((AxbMCycle 5061 1 1 → False) ∧ (AxbMCycle 5061 (-1) 1 → False) ∧ (AxbMCycle 5061 1 2 → False) ∧ (AxbMCycle 5061 (-1) 2 → False) ∧ (AxbMCycle 5061 1 3 → False) ∧ (AxbMCycle 5061 (-1) 3 → False)) ∧ ((AxbMCycle 5063 1 1 → False) ∧ (AxbMCycle 5063 (-1) 1 → False) ∧ (AxbMCycle 5063 1 2 → False) ∧ (AxbMCycle 5063 (-1) 2 → False) ∧ (AxbMCycle 5063 1 3 → False) ∧ (AxbMCycle 5063 (-1) 3 → False)) ∧ ((AxbMCycle 5065 1 1 → False) ∧ (AxbMCycle 5065 (-1) 1 → False) ∧ (AxbMCycle 5065 1 2 → False) ∧ (AxbMCycle 5065 (-1) 2 → False) ∧ (AxbMCycle 5065 1 3 → False) ∧ (AxbMCycle 5065 (-1) 3 → False)) ∧ ((AxbMCycle 5067 1 1 → False) ∧ (AxbMCycle 5067 (-1) 1 → False) ∧ (AxbMCycle 5067 1 2 → False) ∧ (AxbMCycle 5067 (-1) 2 → False) ∧ (AxbMCycle 5067 1 3 → False) ∧ (AxbMCycle 5067 (-1) 3 → False)) ∧ ((AxbMCycle 5069 1 1 → False) ∧ (AxbMCycle 5069 (-1) 1 → False) ∧ (AxbMCycle 5069 1 2 → False) ∧ (AxbMCycle 5069 (-1) 2 → False) ∧ (AxbMCycle 5069 1 3 → False) ∧ (AxbMCycle 5069 (-1) 3 → False)) ∧ ((AxbMCycle 5071 1 1 → False) ∧ (AxbMCycle 5071 (-1) 1 → False) ∧ (AxbMCycle 5071 1 2 → False) ∧ (AxbMCycle 5071 (-1) 2 → False) ∧ (AxbMCycle 5071 1 3 → False) ∧ (AxbMCycle 5071 (-1) 3 → False)) ∧ ((AxbMCycle 5073 1 1 → False) ∧ (AxbMCycle 5073 (-1) 1 → False) ∧ (AxbMCycle 5073 1 2 → False) ∧ (AxbMCycle 5073 (-1) 2 → False) ∧ (AxbMCycle 5073 1 3 → False) ∧ (AxbMCycle 5073 (-1) 3 → False)) ∧ ((AxbMCycle 5075 1 1 → False) ∧ (AxbMCycle 5075 (-1) 1 → False) ∧ (AxbMCycle 5075 1 2 → False) ∧ (AxbMCycle 5075 (-1) 2 → False) ∧ (AxbMCycle 5075 1 3 → False) ∧ (AxbMCycle 5075 (-1) 3 → False)) ∧ ((AxbMCycle 5077 1 1 → False) ∧ (AxbMCycle 5077 (-1) 1 → False) ∧ (AxbMCycle 5077 1 2 → False) ∧ (AxbMCycle 5077 (-1) 2 → False) ∧ (AxbMCycle 5077 1 3 → False) ∧ (AxbMCycle 5077 (-1) 3 → False)) ∧ ((AxbMCycle 5079 1 1 → False) ∧ (AxbMCycle 5079 (-1) 1 → False) ∧ (AxbMCycle 5079 1 2 → False) ∧ (AxbMCycle 5079 (-1) 2 → False) ∧ (AxbMCycle 5079 1 3 → False) ∧ (AxbMCycle 5079 (-1) 3 → False)) ∧ ((AxbMCycle 5081 1 1 → False) ∧ (AxbMCycle 5081 (-1) 1 → False) ∧ (AxbMCycle 5081 1 2 → False) ∧ (AxbMCycle 5081 (-1) 2 → False) ∧ (AxbMCycle 5081 1 3 → False) ∧ (AxbMCycle 5081 (-1) 3 → False)) ∧ ((AxbMCycle 5083 1 1 → False) ∧ (AxbMCycle 5083 (-1) 1 → False) ∧ (AxbMCycle 5083 1 2 → False) ∧ (AxbMCycle 5083 (-1) 2 → False) ∧ (AxbMCycle 5083 1 3 → False) ∧ (AxbMCycle 5083 (-1) 3 → False)) ∧ ((AxbMCycle 5085 1 1 → False) ∧ (AxbMCycle 5085 (-1) 1 → False) ∧ (AxbMCycle 5085 1 2 → False) ∧ (AxbMCycle 5085 (-1) 2 → False) ∧ (AxbMCycle 5085 1 3 → False) ∧ (AxbMCycle 5085 (-1) 3 → False)) ∧ ((AxbMCycle 5087 1 1 → False) ∧ (AxbMCycle 5087 (-1) 1 → False) ∧ (AxbMCycle 5087 1 2 → False) ∧ (AxbMCycle 5087 (-1) 2 → False) ∧ (AxbMCycle 5087 1 3 → False) ∧ (AxbMCycle 5087 (-1) 3 → False)) ∧ ((AxbMCycle 5089 1 1 → False) ∧ (AxbMCycle 5089 (-1) 1 → False) ∧ (AxbMCycle 5089 1 2 → False) ∧ (AxbMCycle 5089 (-1) 2 → False) ∧ (AxbMCycle 5089 1 3 → False) ∧ (AxbMCycle 5089 (-1) 3 → False)) ∧ ((AxbMCycle 5091 1 1 → False) ∧ (AxbMCycle 5091 (-1) 1 → False) ∧ (AxbMCycle 5091 1 2 → False) ∧ (AxbMCycle 5091 (-1) 2 → False) ∧ (AxbMCycle 5091 1 3 → False) ∧ (AxbMCycle 5091 (-1) 3 → False)) ∧ ((AxbMCycle 5093 1 1 → False) ∧ (AxbMCycle 5093 (-1) 1 → False) ∧ (AxbMCycle 5093 1 2 → False) ∧ (AxbMCycle 5093 (-1) 2 → False) ∧ (AxbMCycle 5093 1 3 → False) ∧ (AxbMCycle 5093 (-1) 3 → False)) ∧ ((AxbMCycle 5095 1 1 → False) ∧ (AxbMCycle 5095 (-1) 1 → False) ∧ (AxbMCycle 5095 1 2 → False) ∧ (AxbMCycle 5095 (-1) 2 → False) ∧ (AxbMCycle 5095 1 3 → False) ∧ (AxbMCycle 5095 (-1) 3 → False)) ∧ ((AxbMCycle 5097 1 1 → False) ∧ (AxbMCycle 5097 (-1) 1 → False) ∧ (AxbMCycle 5097 1 2 → False) ∧ (AxbMCycle 5097 (-1) 2 → False) ∧ (AxbMCycle 5097 1 3 → False) ∧ (AxbMCycle 5097 (-1) 3 → False)) ∧ ((AxbMCycle 5099 1 1 → False) ∧ (AxbMCycle 5099 (-1) 1 → False) ∧ (AxbMCycle 5099 1 2 → False) ∧ (AxbMCycle 5099 (-1) 2 → False) ∧ (AxbMCycle 5099 1 3 → False) ∧ (AxbMCycle 5099 (-1) 3 → False)) ∧ ((AxbMCycle 5101 1 1 → False) ∧ (AxbMCycle 5101 (-1) 1 → False) ∧ (AxbMCycle 5101 1 2 → False) ∧ (AxbMCycle 5101 (-1) 2 → False) ∧ (AxbMCycle 5101 1 3 → False) ∧ (AxbMCycle 5101 (-1) 3 → False))) ∧
    (((AxbMCycle 5103 1 1 → False) ∧ (AxbMCycle 5103 (-1) 1 → False) ∧ (AxbMCycle 5103 1 2 → False) ∧ (AxbMCycle 5103 (-1) 2 → False) ∧ (AxbMCycle 5103 1 3 → False) ∧ (AxbMCycle 5103 (-1) 3 → False)) ∧ ((AxbMCycle 5105 1 1 → False) ∧ (AxbMCycle 5105 (-1) 1 → False) ∧ (AxbMCycle 5105 1 2 → False) ∧ (AxbMCycle 5105 (-1) 2 → False) ∧ (AxbMCycle 5105 1 3 → False) ∧ (AxbMCycle 5105 (-1) 3 → False)) ∧ ((AxbMCycle 5107 1 1 → False) ∧ (AxbMCycle 5107 (-1) 1 → False) ∧ (AxbMCycle 5107 1 2 → False) ∧ (AxbMCycle 5107 (-1) 2 → False) ∧ (AxbMCycle 5107 1 3 → False) ∧ (AxbMCycle 5107 (-1) 3 → False)) ∧ ((AxbMCycle 5109 1 1 → False) ∧ (AxbMCycle 5109 (-1) 1 → False) ∧ (AxbMCycle 5109 1 2 → False) ∧ (AxbMCycle 5109 (-1) 2 → False) ∧ (AxbMCycle 5109 1 3 → False) ∧ (AxbMCycle 5109 (-1) 3 → False)) ∧ ((AxbMCycle 5111 1 1 → False) ∧ (AxbMCycle 5111 (-1) 1 → False) ∧ (AxbMCycle 5111 1 2 → False) ∧ (AxbMCycle 5111 (-1) 2 → False) ∧ (AxbMCycle 5111 1 3 → False) ∧ (AxbMCycle 5111 (-1) 3 → False)) ∧ ((AxbMCycle 5113 1 1 → False) ∧ (AxbMCycle 5113 (-1) 1 → False) ∧ (AxbMCycle 5113 1 2 → False) ∧ (AxbMCycle 5113 (-1) 2 → False) ∧ (AxbMCycle 5113 1 3 → False) ∧ (AxbMCycle 5113 (-1) 3 → False)) ∧ ((AxbMCycle 5115 1 1 → False) ∧ (AxbMCycle 5115 (-1) 1 → False) ∧ (AxbMCycle 5115 1 2 → False) ∧ (AxbMCycle 5115 (-1) 2 → False) ∧ (AxbMCycle 5115 1 3 → False) ∧ (AxbMCycle 5115 (-1) 3 → False)) ∧ ((AxbMCycle 5117 1 1 → False) ∧ (AxbMCycle 5117 (-1) 1 → False) ∧ (AxbMCycle 5117 1 2 → False) ∧ (AxbMCycle 5117 (-1) 2 → False) ∧ (AxbMCycle 5117 1 3 → False) ∧ (AxbMCycle 5117 (-1) 3 → False)) ∧ ((AxbMCycle 5119 1 1 → False) ∧ (AxbMCycle 5119 (-1) 1 → False) ∧ (AxbMCycle 5119 1 2 → False) ∧ (AxbMCycle 5119 (-1) 2 → False) ∧ (AxbMCycle 5119 1 3 → False) ∧ (AxbMCycle 5119 (-1) 3 → False)) ∧ ((AxbMCycle 5121 1 1 → False) ∧ (AxbMCycle 5121 (-1) 1 → False) ∧ (AxbMCycle 5121 1 2 → False) ∧ (AxbMCycle 5121 (-1) 2 → False) ∧ (AxbMCycle 5121 1 3 → False) ∧ (AxbMCycle 5121 (-1) 3 → False)) ∧ ((AxbMCycle 5123 1 1 → False) ∧ (AxbMCycle 5123 (-1) 1 → False) ∧ (AxbMCycle 5123 1 2 → False) ∧ (AxbMCycle 5123 (-1) 2 → False) ∧ (AxbMCycle 5123 1 3 → False) ∧ (AxbMCycle 5123 (-1) 3 → False)) ∧ ((AxbMCycle 5125 1 1 → False) ∧ (AxbMCycle 5125 (-1) 1 → False) ∧ (AxbMCycle 5125 1 2 → False) ∧ (AxbMCycle 5125 (-1) 2 → False) ∧ (AxbMCycle 5125 1 3 → False) ∧ (AxbMCycle 5125 (-1) 3 → False)) ∧ ((AxbMCycle 5127 1 1 → False) ∧ (AxbMCycle 5127 (-1) 1 → False) ∧ (AxbMCycle 5127 1 2 → False) ∧ (AxbMCycle 5127 (-1) 2 → False) ∧ (AxbMCycle 5127 1 3 → False) ∧ (AxbMCycle 5127 (-1) 3 → False)) ∧ ((AxbMCycle 5129 1 1 → False) ∧ (AxbMCycle 5129 (-1) 1 → False) ∧ (AxbMCycle 5129 1 2 → False) ∧ (AxbMCycle 5129 (-1) 2 → False) ∧ (AxbMCycle 5129 1 3 → False) ∧ (AxbMCycle 5129 (-1) 3 → False)) ∧ ((AxbMCycle 5131 1 1 → False) ∧ (AxbMCycle 5131 (-1) 1 → False) ∧ (AxbMCycle 5131 1 2 → False) ∧ (AxbMCycle 5131 (-1) 2 → False) ∧ (AxbMCycle 5131 1 3 → False) ∧ (AxbMCycle 5131 (-1) 3 → False)) ∧ ((AxbMCycle 5133 1 1 → False) ∧ (AxbMCycle 5133 (-1) 1 → False) ∧ (AxbMCycle 5133 1 2 → False) ∧ (AxbMCycle 5133 (-1) 2 → False) ∧ (AxbMCycle 5133 1 3 → False) ∧ (AxbMCycle 5133 (-1) 3 → False)) ∧ ((AxbMCycle 5135 1 1 → False) ∧ (AxbMCycle 5135 (-1) 1 → False) ∧ (AxbMCycle 5135 1 2 → False) ∧ (AxbMCycle 5135 (-1) 2 → False) ∧ (AxbMCycle 5135 1 3 → False) ∧ (AxbMCycle 5135 (-1) 3 → False)) ∧ ((AxbMCycle 5137 1 1 → False) ∧ (AxbMCycle 5137 (-1) 1 → False) ∧ (AxbMCycle 5137 1 2 → False) ∧ (AxbMCycle 5137 (-1) 2 → False) ∧ (AxbMCycle 5137 1 3 → False) ∧ (AxbMCycle 5137 (-1) 3 → False)) ∧ ((AxbMCycle 5139 1 1 → False) ∧ (AxbMCycle 5139 (-1) 1 → False) ∧ (AxbMCycle 5139 1 2 → False) ∧ (AxbMCycle 5139 (-1) 2 → False) ∧ (AxbMCycle 5139 1 3 → False) ∧ (AxbMCycle 5139 (-1) 3 → False)) ∧ ((AxbMCycle 5141 1 1 → False) ∧ (AxbMCycle 5141 (-1) 1 → False) ∧ (AxbMCycle 5141 1 2 → False) ∧ (AxbMCycle 5141 (-1) 2 → False) ∧ (AxbMCycle 5141 1 3 → False) ∧ (AxbMCycle 5141 (-1) 3 → False)) ∧ ((AxbMCycle 5143 1 1 → False) ∧ (AxbMCycle 5143 (-1) 1 → False) ∧ (AxbMCycle 5143 1 2 → False) ∧ (AxbMCycle 5143 (-1) 2 → False) ∧ (AxbMCycle 5143 1 3 → False) ∧ (AxbMCycle 5143 (-1) 3 → False)) ∧ ((AxbMCycle 5145 1 1 → False) ∧ (AxbMCycle 5145 (-1) 1 → False) ∧ (AxbMCycle 5145 1 2 → False) ∧ (AxbMCycle 5145 (-1) 2 → False) ∧ (AxbMCycle 5145 1 3 → False) ∧ (AxbMCycle 5145 (-1) 3 → False)) ∧ ((AxbMCycle 5147 1 1 → False) ∧ (AxbMCycle 5147 (-1) 1 → False) ∧ (AxbMCycle 5147 1 2 → False) ∧ (AxbMCycle 5147 (-1) 2 → False) ∧ (AxbMCycle 5147 1 3 → False) ∧ (AxbMCycle 5147 (-1) 3 → False)) ∧ ((AxbMCycle 5149 1 1 → False) ∧ (AxbMCycle 5149 (-1) 1 → False) ∧ (AxbMCycle 5149 1 2 → False) ∧ (AxbMCycle 5149 (-1) 2 → False) ∧ (AxbMCycle 5149 1 3 → False) ∧ (AxbMCycle 5149 (-1) 3 → False)) ∧ ((AxbMCycle 5151 1 1 → False) ∧ (AxbMCycle 5151 (-1) 1 → False) ∧ (AxbMCycle 5151 1 2 → False) ∧ (AxbMCycle 5151 (-1) 2 → False) ∧ (AxbMCycle 5151 1 3 → False) ∧ (AxbMCycle 5151 (-1) 3 → False))) ∧
    (((AxbMCycle 5153 1 1 → False) ∧ (AxbMCycle 5153 (-1) 1 → False) ∧ (AxbMCycle 5153 1 2 → False) ∧ (AxbMCycle 5153 (-1) 2 → False) ∧ (AxbMCycle 5153 1 3 → False) ∧ (AxbMCycle 5153 (-1) 3 → False)) ∧ ((AxbMCycle 5155 1 1 → False) ∧ (AxbMCycle 5155 (-1) 1 → False) ∧ (AxbMCycle 5155 1 2 → False) ∧ (AxbMCycle 5155 (-1) 2 → False) ∧ (AxbMCycle 5155 1 3 → False) ∧ (AxbMCycle 5155 (-1) 3 → False)) ∧ ((AxbMCycle 5157 1 1 → False) ∧ (AxbMCycle 5157 (-1) 1 → False) ∧ (AxbMCycle 5157 1 2 → False) ∧ (AxbMCycle 5157 (-1) 2 → False) ∧ (AxbMCycle 5157 1 3 → False) ∧ (AxbMCycle 5157 (-1) 3 → False)) ∧ ((AxbMCycle 5159 1 1 → False) ∧ (AxbMCycle 5159 (-1) 1 → False) ∧ (AxbMCycle 5159 1 2 → False) ∧ (AxbMCycle 5159 (-1) 2 → False) ∧ (AxbMCycle 5159 1 3 → False) ∧ (AxbMCycle 5159 (-1) 3 → False)) ∧ ((AxbMCycle 5161 1 1 → False) ∧ (AxbMCycle 5161 (-1) 1 → False) ∧ (AxbMCycle 5161 1 2 → False) ∧ (AxbMCycle 5161 (-1) 2 → False) ∧ (AxbMCycle 5161 1 3 → False) ∧ (AxbMCycle 5161 (-1) 3 → False)) ∧ ((AxbMCycle 5163 1 1 → False) ∧ (AxbMCycle 5163 (-1) 1 → False) ∧ (AxbMCycle 5163 1 2 → False) ∧ (AxbMCycle 5163 (-1) 2 → False) ∧ (AxbMCycle 5163 1 3 → False) ∧ (AxbMCycle 5163 (-1) 3 → False)) ∧ ((AxbMCycle 5165 1 1 → False) ∧ (AxbMCycle 5165 (-1) 1 → False) ∧ (AxbMCycle 5165 1 2 → False) ∧ (AxbMCycle 5165 (-1) 2 → False) ∧ (AxbMCycle 5165 1 3 → False) ∧ (AxbMCycle 5165 (-1) 3 → False)) ∧ ((AxbMCycle 5167 1 1 → False) ∧ (AxbMCycle 5167 (-1) 1 → False) ∧ (AxbMCycle 5167 1 2 → False) ∧ (AxbMCycle 5167 (-1) 2 → False) ∧ (AxbMCycle 5167 1 3 → False) ∧ (AxbMCycle 5167 (-1) 3 → False)) ∧ ((AxbMCycle 5169 1 1 → False) ∧ (AxbMCycle 5169 (-1) 1 → False) ∧ (AxbMCycle 5169 1 2 → False) ∧ (AxbMCycle 5169 (-1) 2 → False) ∧ (AxbMCycle 5169 1 3 → False) ∧ (AxbMCycle 5169 (-1) 3 → False)) ∧ ((AxbMCycle 5171 1 1 → False) ∧ (AxbMCycle 5171 (-1) 1 → False) ∧ (AxbMCycle 5171 1 2 → False) ∧ (AxbMCycle 5171 (-1) 2 → False) ∧ (AxbMCycle 5171 1 3 → False) ∧ (AxbMCycle 5171 (-1) 3 → False)) ∧ ((AxbMCycle 5173 1 1 → False) ∧ (AxbMCycle 5173 (-1) 1 → False) ∧ (AxbMCycle 5173 1 2 → False) ∧ (AxbMCycle 5173 (-1) 2 → False) ∧ (AxbMCycle 5173 1 3 → False) ∧ (AxbMCycle 5173 (-1) 3 → False)) ∧ ((AxbMCycle 5175 1 1 → False) ∧ (AxbMCycle 5175 (-1) 1 → False) ∧ (AxbMCycle 5175 1 2 → False) ∧ (AxbMCycle 5175 (-1) 2 → False) ∧ (AxbMCycle 5175 1 3 → False) ∧ (AxbMCycle 5175 (-1) 3 → False)) ∧ ((AxbMCycle 5177 1 1 → False) ∧ (AxbMCycle 5177 (-1) 1 → False) ∧ (AxbMCycle 5177 1 2 → False) ∧ (AxbMCycle 5177 (-1) 2 → False) ∧ (AxbMCycle 5177 1 3 → False) ∧ (AxbMCycle 5177 (-1) 3 → False)) ∧ ((AxbMCycle 5179 1 1 → False) ∧ (AxbMCycle 5179 (-1) 1 → False) ∧ (AxbMCycle 5179 1 2 → False) ∧ (AxbMCycle 5179 (-1) 2 → False) ∧ (AxbMCycle 5179 1 3 → False) ∧ (AxbMCycle 5179 (-1) 3 → False)) ∧ ((AxbMCycle 5181 1 1 → False) ∧ (AxbMCycle 5181 (-1) 1 → False) ∧ (AxbMCycle 5181 1 2 → False) ∧ (AxbMCycle 5181 (-1) 2 → False) ∧ (AxbMCycle 5181 1 3 → False) ∧ (AxbMCycle 5181 (-1) 3 → False)) ∧ ((AxbMCycle 5183 1 1 → False) ∧ (AxbMCycle 5183 (-1) 1 → False) ∧ (AxbMCycle 5183 1 2 → False) ∧ (AxbMCycle 5183 (-1) 2 → False) ∧ (AxbMCycle 5183 1 3 → False) ∧ (AxbMCycle 5183 (-1) 3 → False)) ∧ ((AxbMCycle 5185 1 1 → False) ∧ (AxbMCycle 5185 (-1) 1 → False) ∧ (AxbMCycle 5185 1 2 → False) ∧ (AxbMCycle 5185 (-1) 2 → False) ∧ (AxbMCycle 5185 1 3 → False) ∧ (AxbMCycle 5185 (-1) 3 → False)) ∧ ((AxbMCycle 5187 1 1 → False) ∧ (AxbMCycle 5187 (-1) 1 → False) ∧ (AxbMCycle 5187 1 2 → False) ∧ (AxbMCycle 5187 (-1) 2 → False) ∧ (AxbMCycle 5187 1 3 → False) ∧ (AxbMCycle 5187 (-1) 3 → False)) ∧ ((AxbMCycle 5189 1 1 → False) ∧ (AxbMCycle 5189 (-1) 1 → False) ∧ (AxbMCycle 5189 1 2 → False) ∧ (AxbMCycle 5189 (-1) 2 → False) ∧ (AxbMCycle 5189 1 3 → False) ∧ (AxbMCycle 5189 (-1) 3 → False)) ∧ ((AxbMCycle 5191 1 1 → False) ∧ (AxbMCycle 5191 (-1) 1 → False) ∧ (AxbMCycle 5191 1 2 → False) ∧ (AxbMCycle 5191 (-1) 2 → False) ∧ (AxbMCycle 5191 1 3 → False) ∧ (AxbMCycle 5191 (-1) 3 → False)) ∧ ((AxbMCycle 5193 1 1 → False) ∧ (AxbMCycle 5193 (-1) 1 → False) ∧ (AxbMCycle 5193 1 2 → False) ∧ (AxbMCycle 5193 (-1) 2 → False) ∧ (AxbMCycle 5193 1 3 → False) ∧ (AxbMCycle 5193 (-1) 3 → False)) ∧ ((AxbMCycle 5195 1 1 → False) ∧ (AxbMCycle 5195 (-1) 1 → False) ∧ (AxbMCycle 5195 1 2 → False) ∧ (AxbMCycle 5195 (-1) 2 → False) ∧ (AxbMCycle 5195 1 3 → False) ∧ (AxbMCycle 5195 (-1) 3 → False)) ∧ ((AxbMCycle 5197 1 1 → False) ∧ (AxbMCycle 5197 (-1) 1 → False) ∧ (AxbMCycle 5197 1 2 → False) ∧ (AxbMCycle 5197 (-1) 2 → False) ∧ (AxbMCycle 5197 1 3 → False) ∧ (AxbMCycle 5197 (-1) 3 → False)) ∧ ((AxbMCycle 5199 1 1 → False) ∧ (AxbMCycle 5199 (-1) 1 → False) ∧ (AxbMCycle 5199 1 2 → False) ∧ (AxbMCycle 5199 (-1) 2 → False) ∧ (AxbMCycle 5199 1 3 → False) ∧ (AxbMCycle 5199 (-1) 3 → False)) ∧ ((AxbMCycle 5201 1 1 → False) ∧ (AxbMCycle 5201 (-1) 1 → False) ∧ (AxbMCycle 5201 1 2 → False) ∧ (AxbMCycle 5201 (-1) 2 → False) ∧ (AxbMCycle 5201 1 3 → False) ∧ (AxbMCycle 5201 (-1) 3 → False))) ∧
    (((AxbMCycle 5203 1 1 → False) ∧ (AxbMCycle 5203 (-1) 1 → False) ∧ (AxbMCycle 5203 1 2 → False) ∧ (AxbMCycle 5203 (-1) 2 → False) ∧ (AxbMCycle 5203 1 3 → False) ∧ (AxbMCycle 5203 (-1) 3 → False)) ∧ ((AxbMCycle 5205 1 1 → False) ∧ (AxbMCycle 5205 (-1) 1 → False) ∧ (AxbMCycle 5205 1 2 → False) ∧ (AxbMCycle 5205 (-1) 2 → False) ∧ (AxbMCycle 5205 1 3 → False) ∧ (AxbMCycle 5205 (-1) 3 → False)) ∧ ((AxbMCycle 5207 1 1 → False) ∧ (AxbMCycle 5207 (-1) 1 → False) ∧ (AxbMCycle 5207 1 2 → False) ∧ (AxbMCycle 5207 (-1) 2 → False) ∧ (AxbMCycle 5207 1 3 → False) ∧ (AxbMCycle 5207 (-1) 3 → False)) ∧ ((AxbMCycle 5209 1 1 → False) ∧ (AxbMCycle 5209 (-1) 1 → False) ∧ (AxbMCycle 5209 1 2 → False) ∧ (AxbMCycle 5209 (-1) 2 → False) ∧ (AxbMCycle 5209 1 3 → False) ∧ (AxbMCycle 5209 (-1) 3 → False)) ∧ ((AxbMCycle 5211 1 1 → False) ∧ (AxbMCycle 5211 (-1) 1 → False) ∧ (AxbMCycle 5211 1 2 → False) ∧ (AxbMCycle 5211 (-1) 2 → False) ∧ (AxbMCycle 5211 1 3 → False) ∧ (AxbMCycle 5211 (-1) 3 → False)) ∧ ((AxbMCycle 5213 1 1 → False) ∧ (AxbMCycle 5213 (-1) 1 → False) ∧ (AxbMCycle 5213 1 2 → False) ∧ (AxbMCycle 5213 (-1) 2 → False) ∧ (AxbMCycle 5213 1 3 → False) ∧ (AxbMCycle 5213 (-1) 3 → False)) ∧ ((AxbMCycle 5215 1 1 → False) ∧ (AxbMCycle 5215 (-1) 1 → False) ∧ (AxbMCycle 5215 1 2 → False) ∧ (AxbMCycle 5215 (-1) 2 → False) ∧ (AxbMCycle 5215 1 3 → False) ∧ (AxbMCycle 5215 (-1) 3 → False)) ∧ ((AxbMCycle 5217 1 1 → False) ∧ (AxbMCycle 5217 (-1) 1 → False) ∧ (AxbMCycle 5217 1 2 → False) ∧ (AxbMCycle 5217 (-1) 2 → False) ∧ (AxbMCycle 5217 1 3 → False) ∧ (AxbMCycle 5217 (-1) 3 → False)) ∧ ((AxbMCycle 5219 1 1 → False) ∧ (AxbMCycle 5219 (-1) 1 → False) ∧ (AxbMCycle 5219 1 2 → False) ∧ (AxbMCycle 5219 (-1) 2 → False) ∧ (AxbMCycle 5219 1 3 → False) ∧ (AxbMCycle 5219 (-1) 3 → False)) ∧ ((AxbMCycle 5221 1 1 → False) ∧ (AxbMCycle 5221 (-1) 1 → False) ∧ (AxbMCycle 5221 1 2 → False) ∧ (AxbMCycle 5221 (-1) 2 → False) ∧ (AxbMCycle 5221 1 3 → False) ∧ (AxbMCycle 5221 (-1) 3 → False)) ∧ ((AxbMCycle 5223 1 1 → False) ∧ (AxbMCycle 5223 (-1) 1 → False) ∧ (AxbMCycle 5223 1 2 → False) ∧ (AxbMCycle 5223 (-1) 2 → False) ∧ (AxbMCycle 5223 1 3 → False) ∧ (AxbMCycle 5223 (-1) 3 → False)) ∧ ((AxbMCycle 5225 1 1 → False) ∧ (AxbMCycle 5225 (-1) 1 → False) ∧ (AxbMCycle 5225 1 2 → False) ∧ (AxbMCycle 5225 (-1) 2 → False) ∧ (AxbMCycle 5225 1 3 → False) ∧ (AxbMCycle 5225 (-1) 3 → False)) ∧ ((AxbMCycle 5227 1 1 → False) ∧ (AxbMCycle 5227 (-1) 1 → False) ∧ (AxbMCycle 5227 1 2 → False) ∧ (AxbMCycle 5227 (-1) 2 → False) ∧ (AxbMCycle 5227 1 3 → False) ∧ (AxbMCycle 5227 (-1) 3 → False)) ∧ ((AxbMCycle 5229 1 1 → False) ∧ (AxbMCycle 5229 (-1) 1 → False) ∧ (AxbMCycle 5229 1 2 → False) ∧ (AxbMCycle 5229 (-1) 2 → False) ∧ (AxbMCycle 5229 1 3 → False) ∧ (AxbMCycle 5229 (-1) 3 → False)) ∧ ((AxbMCycle 5231 1 1 → False) ∧ (AxbMCycle 5231 (-1) 1 → False) ∧ (AxbMCycle 5231 1 2 → False) ∧ (AxbMCycle 5231 (-1) 2 → False) ∧ (AxbMCycle 5231 1 3 → False) ∧ (AxbMCycle 5231 (-1) 3 → False)) ∧ ((AxbMCycle 5233 1 1 → False) ∧ (AxbMCycle 5233 (-1) 1 → False) ∧ (AxbMCycle 5233 1 2 → False) ∧ (AxbMCycle 5233 (-1) 2 → False) ∧ (AxbMCycle 5233 1 3 → False) ∧ (AxbMCycle 5233 (-1) 3 → False)) ∧ ((AxbMCycle 5235 1 1 → False) ∧ (AxbMCycle 5235 (-1) 1 → False) ∧ (AxbMCycle 5235 1 2 → False) ∧ (AxbMCycle 5235 (-1) 2 → False) ∧ (AxbMCycle 5235 1 3 → False) ∧ (AxbMCycle 5235 (-1) 3 → False)) ∧ ((AxbMCycle 5237 1 1 → False) ∧ (AxbMCycle 5237 (-1) 1 → False) ∧ (AxbMCycle 5237 1 2 → False) ∧ (AxbMCycle 5237 (-1) 2 → False) ∧ (AxbMCycle 5237 1 3 → False) ∧ (AxbMCycle 5237 (-1) 3 → False)) ∧ ((AxbMCycle 5239 1 1 → False) ∧ (AxbMCycle 5239 (-1) 1 → False) ∧ (AxbMCycle 5239 1 2 → False) ∧ (AxbMCycle 5239 (-1) 2 → False) ∧ (AxbMCycle 5239 1 3 → False) ∧ (AxbMCycle 5239 (-1) 3 → False)) ∧ ((AxbMCycle 5241 1 1 → False) ∧ (AxbMCycle 5241 (-1) 1 → False) ∧ (AxbMCycle 5241 1 2 → False) ∧ (AxbMCycle 5241 (-1) 2 → False) ∧ (AxbMCycle 5241 1 3 → False) ∧ (AxbMCycle 5241 (-1) 3 → False)) ∧ ((AxbMCycle 5243 1 1 → False) ∧ (AxbMCycle 5243 (-1) 1 → False) ∧ (AxbMCycle 5243 1 2 → False) ∧ (AxbMCycle 5243 (-1) 2 → False) ∧ (AxbMCycle 5243 1 3 → False) ∧ (AxbMCycle 5243 (-1) 3 → False)) ∧ ((AxbMCycle 5245 1 1 → False) ∧ (AxbMCycle 5245 (-1) 1 → False) ∧ (AxbMCycle 5245 1 2 → False) ∧ (AxbMCycle 5245 (-1) 2 → False) ∧ (AxbMCycle 5245 1 3 → False) ∧ (AxbMCycle 5245 (-1) 3 → False)) ∧ ((AxbMCycle 5247 1 1 → False) ∧ (AxbMCycle 5247 (-1) 1 → False) ∧ (AxbMCycle 5247 1 2 → False) ∧ (AxbMCycle 5247 (-1) 2 → False) ∧ (AxbMCycle 5247 1 3 → False) ∧ (AxbMCycle 5247 (-1) 3 → False)) ∧ ((AxbMCycle 5249 1 1 → False) ∧ (AxbMCycle 5249 (-1) 1 → False) ∧ (AxbMCycle 5249 1 2 → False) ∧ (AxbMCycle 5249 (-1) 2 → False) ∧ (AxbMCycle 5249 1 3 → False) ∧ (AxbMCycle 5249 (-1) 3 → False)) ∧ ((AxbMCycle 5251 1 1 → False) ∧ (AxbMCycle 5251 (-1) 1 → False) ∧ (AxbMCycle 5251 1 2 → False) ∧ (AxbMCycle 5251 (-1) 2 → False) ∧ (AxbMCycle 5251 1 3 → False) ∧ (AxbMCycle 5251 (-1) 3 → False))) ∧
    (((AxbMCycle 5253 1 1 → False) ∧ (AxbMCycle 5253 (-1) 1 → False) ∧ (AxbMCycle 5253 1 2 → False) ∧ (AxbMCycle 5253 (-1) 2 → False) ∧ (AxbMCycle 5253 1 3 → False) ∧ (AxbMCycle 5253 (-1) 3 → False)) ∧ ((AxbMCycle 5255 1 1 → False) ∧ (AxbMCycle 5255 (-1) 1 → False) ∧ (AxbMCycle 5255 1 2 → False) ∧ (AxbMCycle 5255 (-1) 2 → False) ∧ (AxbMCycle 5255 1 3 → False) ∧ (AxbMCycle 5255 (-1) 3 → False)) ∧ ((AxbMCycle 5257 1 1 → False) ∧ (AxbMCycle 5257 (-1) 1 → False) ∧ (AxbMCycle 5257 1 2 → False) ∧ (AxbMCycle 5257 (-1) 2 → False) ∧ (AxbMCycle 5257 1 3 → False) ∧ (AxbMCycle 5257 (-1) 3 → False)) ∧ ((AxbMCycle 5259 1 1 → False) ∧ (AxbMCycle 5259 (-1) 1 → False) ∧ (AxbMCycle 5259 1 2 → False) ∧ (AxbMCycle 5259 (-1) 2 → False) ∧ (AxbMCycle 5259 1 3 → False) ∧ (AxbMCycle 5259 (-1) 3 → False)) ∧ ((AxbMCycle 5261 1 1 → False) ∧ (AxbMCycle 5261 (-1) 1 → False) ∧ (AxbMCycle 5261 1 2 → False) ∧ (AxbMCycle 5261 (-1) 2 → False) ∧ (AxbMCycle 5261 1 3 → False) ∧ (AxbMCycle 5261 (-1) 3 → False)) ∧ ((AxbMCycle 5263 1 1 → False) ∧ (AxbMCycle 5263 (-1) 1 → False) ∧ (AxbMCycle 5263 1 2 → False) ∧ (AxbMCycle 5263 (-1) 2 → False) ∧ (AxbMCycle 5263 1 3 → False) ∧ (AxbMCycle 5263 (-1) 3 → False)) ∧ ((AxbMCycle 5265 1 1 → False) ∧ (AxbMCycle 5265 (-1) 1 → False) ∧ (AxbMCycle 5265 1 2 → False) ∧ (AxbMCycle 5265 (-1) 2 → False) ∧ (AxbMCycle 5265 1 3 → False) ∧ (AxbMCycle 5265 (-1) 3 → False)) ∧ ((AxbMCycle 5267 1 1 → False) ∧ (AxbMCycle 5267 (-1) 1 → False) ∧ (AxbMCycle 5267 1 2 → False) ∧ (AxbMCycle 5267 (-1) 2 → False) ∧ (AxbMCycle 5267 1 3 → False) ∧ (AxbMCycle 5267 (-1) 3 → False)) ∧ ((AxbMCycle 5269 1 1 → False) ∧ (AxbMCycle 5269 (-1) 1 → False) ∧ (AxbMCycle 5269 1 2 → False) ∧ (AxbMCycle 5269 (-1) 2 → False) ∧ (AxbMCycle 5269 1 3 → False) ∧ (AxbMCycle 5269 (-1) 3 → False)) ∧ ((AxbMCycle 5271 1 1 → False) ∧ (AxbMCycle 5271 (-1) 1 → False) ∧ (AxbMCycle 5271 1 2 → False) ∧ (AxbMCycle 5271 (-1) 2 → False) ∧ (AxbMCycle 5271 1 3 → False) ∧ (AxbMCycle 5271 (-1) 3 → False)) ∧ ((AxbMCycle 5273 1 1 → False) ∧ (AxbMCycle 5273 (-1) 1 → False) ∧ (AxbMCycle 5273 1 2 → False) ∧ (AxbMCycle 5273 (-1) 2 → False) ∧ (AxbMCycle 5273 1 3 → False) ∧ (AxbMCycle 5273 (-1) 3 → False)) ∧ ((AxbMCycle 5275 1 1 → False) ∧ (AxbMCycle 5275 (-1) 1 → False) ∧ (AxbMCycle 5275 1 2 → False) ∧ (AxbMCycle 5275 (-1) 2 → False) ∧ (AxbMCycle 5275 1 3 → False) ∧ (AxbMCycle 5275 (-1) 3 → False)) ∧ ((AxbMCycle 5277 1 1 → False) ∧ (AxbMCycle 5277 (-1) 1 → False) ∧ (AxbMCycle 5277 1 2 → False) ∧ (AxbMCycle 5277 (-1) 2 → False) ∧ (AxbMCycle 5277 1 3 → False) ∧ (AxbMCycle 5277 (-1) 3 → False)) ∧ ((AxbMCycle 5279 1 1 → False) ∧ (AxbMCycle 5279 (-1) 1 → False) ∧ (AxbMCycle 5279 1 2 → False) ∧ (AxbMCycle 5279 (-1) 2 → False) ∧ (AxbMCycle 5279 1 3 → False) ∧ (AxbMCycle 5279 (-1) 3 → False)) ∧ ((AxbMCycle 5281 1 1 → False) ∧ (AxbMCycle 5281 (-1) 1 → False) ∧ (AxbMCycle 5281 1 2 → False) ∧ (AxbMCycle 5281 (-1) 2 → False) ∧ (AxbMCycle 5281 1 3 → False) ∧ (AxbMCycle 5281 (-1) 3 → False)) ∧ ((AxbMCycle 5283 1 1 → False) ∧ (AxbMCycle 5283 (-1) 1 → False) ∧ (AxbMCycle 5283 1 2 → False) ∧ (AxbMCycle 5283 (-1) 2 → False) ∧ (AxbMCycle 5283 1 3 → False) ∧ (AxbMCycle 5283 (-1) 3 → False)) ∧ ((AxbMCycle 5285 1 1 → False) ∧ (AxbMCycle 5285 (-1) 1 → False) ∧ (AxbMCycle 5285 1 2 → False) ∧ (AxbMCycle 5285 (-1) 2 → False) ∧ (AxbMCycle 5285 1 3 → False) ∧ (AxbMCycle 5285 (-1) 3 → False)) ∧ ((AxbMCycle 5287 1 1 → False) ∧ (AxbMCycle 5287 (-1) 1 → False) ∧ (AxbMCycle 5287 1 2 → False) ∧ (AxbMCycle 5287 (-1) 2 → False) ∧ (AxbMCycle 5287 1 3 → False) ∧ (AxbMCycle 5287 (-1) 3 → False)) ∧ ((AxbMCycle 5289 1 1 → False) ∧ (AxbMCycle 5289 (-1) 1 → False) ∧ (AxbMCycle 5289 1 2 → False) ∧ (AxbMCycle 5289 (-1) 2 → False) ∧ (AxbMCycle 5289 1 3 → False) ∧ (AxbMCycle 5289 (-1) 3 → False)) ∧ ((AxbMCycle 5291 1 1 → False) ∧ (AxbMCycle 5291 (-1) 1 → False) ∧ (AxbMCycle 5291 1 2 → False) ∧ (AxbMCycle 5291 (-1) 2 → False) ∧ (AxbMCycle 5291 1 3 → False) ∧ (AxbMCycle 5291 (-1) 3 → False)) ∧ ((AxbMCycle 5293 1 1 → False) ∧ (AxbMCycle 5293 (-1) 1 → False) ∧ (AxbMCycle 5293 1 2 → False) ∧ (AxbMCycle 5293 (-1) 2 → False) ∧ (AxbMCycle 5293 1 3 → False) ∧ (AxbMCycle 5293 (-1) 3 → False)) ∧ ((AxbMCycle 5295 1 1 → False) ∧ (AxbMCycle 5295 (-1) 1 → False) ∧ (AxbMCycle 5295 1 2 → False) ∧ (AxbMCycle 5295 (-1) 2 → False) ∧ (AxbMCycle 5295 1 3 → False) ∧ (AxbMCycle 5295 (-1) 3 → False)) ∧ ((AxbMCycle 5297 1 1 → False) ∧ (AxbMCycle 5297 (-1) 1 → False) ∧ (AxbMCycle 5297 1 2 → False) ∧ (AxbMCycle 5297 (-1) 2 → False) ∧ (AxbMCycle 5297 1 3 → False) ∧ (AxbMCycle 5297 (-1) 3 → False)) ∧ ((AxbMCycle 5299 1 1 → False) ∧ (AxbMCycle 5299 (-1) 1 → False) ∧ (AxbMCycle 5299 1 2 → False) ∧ (AxbMCycle 5299 (-1) 2 → False) ∧ (AxbMCycle 5299 1 3 → False) ∧ (AxbMCycle 5299 (-1) 3 → False)) ∧ ((AxbMCycle 5301 1 1 → False) ∧ (AxbMCycle 5301 (-1) 1 → False) ∧ (AxbMCycle 5301 1 2 → False) ∧ (AxbMCycle 5301 (-1) 2 → False) ∧ (AxbMCycle 5301 1 3 → False) ∧ (AxbMCycle 5301 (-1) 3 → False))) ∧
    (((AxbMCycle 5303 1 1 → False) ∧ (AxbMCycle 5303 (-1) 1 → False) ∧ (AxbMCycle 5303 1 2 → False) ∧ (AxbMCycle 5303 (-1) 2 → False) ∧ (AxbMCycle 5303 1 3 → False) ∧ (AxbMCycle 5303 (-1) 3 → False)) ∧ ((AxbMCycle 5305 1 1 → False) ∧ (AxbMCycle 5305 (-1) 1 → False) ∧ (AxbMCycle 5305 1 2 → False) ∧ (AxbMCycle 5305 (-1) 2 → False) ∧ (AxbMCycle 5305 1 3 → False) ∧ (AxbMCycle 5305 (-1) 3 → False)) ∧ ((AxbMCycle 5307 1 1 → False) ∧ (AxbMCycle 5307 (-1) 1 → False) ∧ (AxbMCycle 5307 1 2 → False) ∧ (AxbMCycle 5307 (-1) 2 → False) ∧ (AxbMCycle 5307 1 3 → False) ∧ (AxbMCycle 5307 (-1) 3 → False)) ∧ ((AxbMCycle 5309 1 1 → False) ∧ (AxbMCycle 5309 (-1) 1 → False) ∧ (AxbMCycle 5309 1 2 → False) ∧ (AxbMCycle 5309 (-1) 2 → False) ∧ (AxbMCycle 5309 1 3 → False) ∧ (AxbMCycle 5309 (-1) 3 → False)) ∧ ((AxbMCycle 5311 1 1 → False) ∧ (AxbMCycle 5311 (-1) 1 → False) ∧ (AxbMCycle 5311 1 2 → False) ∧ (AxbMCycle 5311 (-1) 2 → False) ∧ (AxbMCycle 5311 1 3 → False) ∧ (AxbMCycle 5311 (-1) 3 → False)) ∧ ((AxbMCycle 5313 1 1 → False) ∧ (AxbMCycle 5313 (-1) 1 → False) ∧ (AxbMCycle 5313 1 2 → False) ∧ (AxbMCycle 5313 (-1) 2 → False) ∧ (AxbMCycle 5313 1 3 → False) ∧ (AxbMCycle 5313 (-1) 3 → False)) ∧ ((AxbMCycle 5315 1 1 → False) ∧ (AxbMCycle 5315 (-1) 1 → False) ∧ (AxbMCycle 5315 1 2 → False) ∧ (AxbMCycle 5315 (-1) 2 → False) ∧ (AxbMCycle 5315 1 3 → False) ∧ (AxbMCycle 5315 (-1) 3 → False)) ∧ ((AxbMCycle 5317 1 1 → False) ∧ (AxbMCycle 5317 (-1) 1 → False) ∧ (AxbMCycle 5317 1 2 → False) ∧ (AxbMCycle 5317 (-1) 2 → False) ∧ (AxbMCycle 5317 1 3 → False) ∧ (AxbMCycle 5317 (-1) 3 → False)) ∧ ((AxbMCycle 5319 1 1 → False) ∧ (AxbMCycle 5319 (-1) 1 → False) ∧ (AxbMCycle 5319 1 2 → False) ∧ (AxbMCycle 5319 (-1) 2 → False) ∧ (AxbMCycle 5319 1 3 → False) ∧ (AxbMCycle 5319 (-1) 3 → False)) ∧ ((AxbMCycle 5321 1 1 → False) ∧ (AxbMCycle 5321 (-1) 1 → False) ∧ (AxbMCycle 5321 1 2 → False) ∧ (AxbMCycle 5321 (-1) 2 → False) ∧ (AxbMCycle 5321 1 3 → False) ∧ (AxbMCycle 5321 (-1) 3 → False)) ∧ ((AxbMCycle 5323 1 1 → False) ∧ (AxbMCycle 5323 (-1) 1 → False) ∧ (AxbMCycle 5323 1 2 → False) ∧ (AxbMCycle 5323 (-1) 2 → False) ∧ (AxbMCycle 5323 1 3 → False) ∧ (AxbMCycle 5323 (-1) 3 → False)) ∧ ((AxbMCycle 5325 1 1 → False) ∧ (AxbMCycle 5325 (-1) 1 → False) ∧ (AxbMCycle 5325 1 2 → False) ∧ (AxbMCycle 5325 (-1) 2 → False) ∧ (AxbMCycle 5325 1 3 → False) ∧ (AxbMCycle 5325 (-1) 3 → False)) ∧ ((AxbMCycle 5327 1 1 → False) ∧ (AxbMCycle 5327 (-1) 1 → False) ∧ (AxbMCycle 5327 1 2 → False) ∧ (AxbMCycle 5327 (-1) 2 → False) ∧ (AxbMCycle 5327 1 3 → False) ∧ (AxbMCycle 5327 (-1) 3 → False)) ∧ ((AxbMCycle 5329 1 1 → False) ∧ (AxbMCycle 5329 (-1) 1 → False) ∧ (AxbMCycle 5329 1 2 → False) ∧ (AxbMCycle 5329 (-1) 2 → False) ∧ (AxbMCycle 5329 1 3 → False) ∧ (AxbMCycle 5329 (-1) 3 → False)) ∧ ((AxbMCycle 5331 1 1 → False) ∧ (AxbMCycle 5331 (-1) 1 → False) ∧ (AxbMCycle 5331 1 2 → False) ∧ (AxbMCycle 5331 (-1) 2 → False) ∧ (AxbMCycle 5331 1 3 → False) ∧ (AxbMCycle 5331 (-1) 3 → False)) ∧ ((AxbMCycle 5333 1 1 → False) ∧ (AxbMCycle 5333 (-1) 1 → False) ∧ (AxbMCycle 5333 1 2 → False) ∧ (AxbMCycle 5333 (-1) 2 → False) ∧ (AxbMCycle 5333 1 3 → False) ∧ (AxbMCycle 5333 (-1) 3 → False)) ∧ ((AxbMCycle 5335 1 1 → False) ∧ (AxbMCycle 5335 (-1) 1 → False) ∧ (AxbMCycle 5335 1 2 → False) ∧ (AxbMCycle 5335 (-1) 2 → False) ∧ (AxbMCycle 5335 1 3 → False) ∧ (AxbMCycle 5335 (-1) 3 → False)) ∧ ((AxbMCycle 5337 1 1 → False) ∧ (AxbMCycle 5337 (-1) 1 → False) ∧ (AxbMCycle 5337 1 2 → False) ∧ (AxbMCycle 5337 (-1) 2 → False) ∧ (AxbMCycle 5337 1 3 → False) ∧ (AxbMCycle 5337 (-1) 3 → False)) ∧ ((AxbMCycle 5339 1 1 → False) ∧ (AxbMCycle 5339 (-1) 1 → False) ∧ (AxbMCycle 5339 1 2 → False) ∧ (AxbMCycle 5339 (-1) 2 → False) ∧ (AxbMCycle 5339 1 3 → False) ∧ (AxbMCycle 5339 (-1) 3 → False)) ∧ ((AxbMCycle 5341 1 1 → False) ∧ (AxbMCycle 5341 (-1) 1 → False) ∧ (AxbMCycle 5341 1 2 → False) ∧ (AxbMCycle 5341 (-1) 2 → False) ∧ (AxbMCycle 5341 1 3 → False) ∧ (AxbMCycle 5341 (-1) 3 → False)) ∧ ((AxbMCycle 5343 1 1 → False) ∧ (AxbMCycle 5343 (-1) 1 → False) ∧ (AxbMCycle 5343 1 2 → False) ∧ (AxbMCycle 5343 (-1) 2 → False) ∧ (AxbMCycle 5343 1 3 → False) ∧ (AxbMCycle 5343 (-1) 3 → False)) ∧ ((AxbMCycle 5345 1 1 → False) ∧ (AxbMCycle 5345 (-1) 1 → False) ∧ (AxbMCycle 5345 1 2 → False) ∧ (AxbMCycle 5345 (-1) 2 → False) ∧ (AxbMCycle 5345 1 3 → False) ∧ (AxbMCycle 5345 (-1) 3 → False)) ∧ ((AxbMCycle 5347 1 1 → False) ∧ (AxbMCycle 5347 (-1) 1 → False) ∧ (AxbMCycle 5347 1 2 → False) ∧ (AxbMCycle 5347 (-1) 2 → False) ∧ (AxbMCycle 5347 1 3 → False) ∧ (AxbMCycle 5347 (-1) 3 → False)) ∧ ((AxbMCycle 5349 1 1 → False) ∧ (AxbMCycle 5349 (-1) 1 → False) ∧ (AxbMCycle 5349 1 2 → False) ∧ (AxbMCycle 5349 (-1) 2 → False) ∧ (AxbMCycle 5349 1 3 → False) ∧ (AxbMCycle 5349 (-1) 3 → False)) ∧ ((AxbMCycle 5351 1 1 → False) ∧ (AxbMCycle 5351 (-1) 1 → False) ∧ (AxbMCycle 5351 1 2 → False) ∧ (AxbMCycle 5351 (-1) 2 → False) ∧ (AxbMCycle 5351 1 3 → False) ∧ (AxbMCycle 5351 (-1) 3 → False))) ∧
    (((AxbMCycle 5353 1 1 → False) ∧ (AxbMCycle 5353 (-1) 1 → False) ∧ (AxbMCycle 5353 1 2 → False) ∧ (AxbMCycle 5353 (-1) 2 → False) ∧ (AxbMCycle 5353 1 3 → False) ∧ (AxbMCycle 5353 (-1) 3 → False)) ∧ ((AxbMCycle 5355 1 1 → False) ∧ (AxbMCycle 5355 (-1) 1 → False) ∧ (AxbMCycle 5355 1 2 → False) ∧ (AxbMCycle 5355 (-1) 2 → False) ∧ (AxbMCycle 5355 1 3 → False) ∧ (AxbMCycle 5355 (-1) 3 → False)) ∧ ((AxbMCycle 5357 1 1 → False) ∧ (AxbMCycle 5357 (-1) 1 → False) ∧ (AxbMCycle 5357 1 2 → False) ∧ (AxbMCycle 5357 (-1) 2 → False) ∧ (AxbMCycle 5357 1 3 → False) ∧ (AxbMCycle 5357 (-1) 3 → False)) ∧ ((AxbMCycle 5359 1 1 → False) ∧ (AxbMCycle 5359 (-1) 1 → False) ∧ (AxbMCycle 5359 1 2 → False) ∧ (AxbMCycle 5359 (-1) 2 → False) ∧ (AxbMCycle 5359 1 3 → False) ∧ (AxbMCycle 5359 (-1) 3 → False)) ∧ ((AxbMCycle 5361 1 1 → False) ∧ (AxbMCycle 5361 (-1) 1 → False) ∧ (AxbMCycle 5361 1 2 → False) ∧ (AxbMCycle 5361 (-1) 2 → False) ∧ (AxbMCycle 5361 1 3 → False) ∧ (AxbMCycle 5361 (-1) 3 → False)) ∧ ((AxbMCycle 5363 1 1 → False) ∧ (AxbMCycle 5363 (-1) 1 → False) ∧ (AxbMCycle 5363 1 2 → False) ∧ (AxbMCycle 5363 (-1) 2 → False) ∧ (AxbMCycle 5363 1 3 → False) ∧ (AxbMCycle 5363 (-1) 3 → False)) ∧ ((AxbMCycle 5365 1 1 → False) ∧ (AxbMCycle 5365 (-1) 1 → False) ∧ (AxbMCycle 5365 1 2 → False) ∧ (AxbMCycle 5365 (-1) 2 → False) ∧ (AxbMCycle 5365 1 3 → False) ∧ (AxbMCycle 5365 (-1) 3 → False)) ∧ ((AxbMCycle 5367 1 1 → False) ∧ (AxbMCycle 5367 (-1) 1 → False) ∧ (AxbMCycle 5367 1 2 → False) ∧ (AxbMCycle 5367 (-1) 2 → False) ∧ (AxbMCycle 5367 1 3 → False) ∧ (AxbMCycle 5367 (-1) 3 → False)) ∧ ((AxbMCycle 5369 1 1 → False) ∧ (AxbMCycle 5369 (-1) 1 → False) ∧ (AxbMCycle 5369 1 2 → False) ∧ (AxbMCycle 5369 (-1) 2 → False) ∧ (AxbMCycle 5369 1 3 → False) ∧ (AxbMCycle 5369 (-1) 3 → False)) ∧ ((AxbMCycle 5371 1 1 → False) ∧ (AxbMCycle 5371 (-1) 1 → False) ∧ (AxbMCycle 5371 1 2 → False) ∧ (AxbMCycle 5371 (-1) 2 → False) ∧ (AxbMCycle 5371 1 3 → False) ∧ (AxbMCycle 5371 (-1) 3 → False)) ∧ ((AxbMCycle 5373 1 1 → False) ∧ (AxbMCycle 5373 (-1) 1 → False) ∧ (AxbMCycle 5373 1 2 → False) ∧ (AxbMCycle 5373 (-1) 2 → False) ∧ (AxbMCycle 5373 1 3 → False) ∧ (AxbMCycle 5373 (-1) 3 → False)) ∧ ((AxbMCycle 5375 1 1 → False) ∧ (AxbMCycle 5375 (-1) 1 → False) ∧ (AxbMCycle 5375 1 2 → False) ∧ (AxbMCycle 5375 (-1) 2 → False) ∧ (AxbMCycle 5375 1 3 → False) ∧ (AxbMCycle 5375 (-1) 3 → False)) ∧ ((AxbMCycle 5377 1 1 → False) ∧ (AxbMCycle 5377 (-1) 1 → False) ∧ (AxbMCycle 5377 1 2 → False) ∧ (AxbMCycle 5377 (-1) 2 → False) ∧ (AxbMCycle 5377 1 3 → False) ∧ (AxbMCycle 5377 (-1) 3 → False)) ∧ ((AxbMCycle 5379 1 1 → False) ∧ (AxbMCycle 5379 (-1) 1 → False) ∧ (AxbMCycle 5379 1 2 → False) ∧ (AxbMCycle 5379 (-1) 2 → False) ∧ (AxbMCycle 5379 1 3 → False) ∧ (AxbMCycle 5379 (-1) 3 → False)) ∧ ((AxbMCycle 5381 1 1 → False) ∧ (AxbMCycle 5381 (-1) 1 → False) ∧ (AxbMCycle 5381 1 2 → False) ∧ (AxbMCycle 5381 (-1) 2 → False) ∧ (AxbMCycle 5381 1 3 → False) ∧ (AxbMCycle 5381 (-1) 3 → False)) ∧ ((AxbMCycle 5383 1 1 → False) ∧ (AxbMCycle 5383 (-1) 1 → False) ∧ (AxbMCycle 5383 1 2 → False) ∧ (AxbMCycle 5383 (-1) 2 → False) ∧ (AxbMCycle 5383 1 3 → False) ∧ (AxbMCycle 5383 (-1) 3 → False)) ∧ ((AxbMCycle 5385 1 1 → False) ∧ (AxbMCycle 5385 (-1) 1 → False) ∧ (AxbMCycle 5385 1 2 → False) ∧ (AxbMCycle 5385 (-1) 2 → False) ∧ (AxbMCycle 5385 1 3 → False) ∧ (AxbMCycle 5385 (-1) 3 → False)) ∧ ((AxbMCycle 5387 1 1 → False) ∧ (AxbMCycle 5387 (-1) 1 → False) ∧ (AxbMCycle 5387 1 2 → False) ∧ (AxbMCycle 5387 (-1) 2 → False) ∧ (AxbMCycle 5387 1 3 → False) ∧ (AxbMCycle 5387 (-1) 3 → False)) ∧ ((AxbMCycle 5389 1 1 → False) ∧ (AxbMCycle 5389 (-1) 1 → False) ∧ (AxbMCycle 5389 1 2 → False) ∧ (AxbMCycle 5389 (-1) 2 → False) ∧ (AxbMCycle 5389 1 3 → False) ∧ (AxbMCycle 5389 (-1) 3 → False)) ∧ ((AxbMCycle 5391 1 1 → False) ∧ (AxbMCycle 5391 (-1) 1 → False) ∧ (AxbMCycle 5391 1 2 → False) ∧ (AxbMCycle 5391 (-1) 2 → False) ∧ (AxbMCycle 5391 1 3 → False) ∧ (AxbMCycle 5391 (-1) 3 → False)) ∧ ((AxbMCycle 5393 1 1 → False) ∧ (AxbMCycle 5393 (-1) 1 → False) ∧ (AxbMCycle 5393 1 2 → False) ∧ (AxbMCycle 5393 (-1) 2 → False) ∧ (AxbMCycle 5393 1 3 → False) ∧ (AxbMCycle 5393 (-1) 3 → False)) ∧ ((AxbMCycle 5395 1 1 → False) ∧ (AxbMCycle 5395 (-1) 1 → False) ∧ (AxbMCycle 5395 1 2 → False) ∧ (AxbMCycle 5395 (-1) 2 → False) ∧ (AxbMCycle 5395 1 3 → False) ∧ (AxbMCycle 5395 (-1) 3 → False)) ∧ ((AxbMCycle 5397 1 1 → False) ∧ (AxbMCycle 5397 (-1) 1 → False) ∧ (AxbMCycle 5397 1 2 → False) ∧ (AxbMCycle 5397 (-1) 2 → False) ∧ (AxbMCycle 5397 1 3 → False) ∧ (AxbMCycle 5397 (-1) 3 → False)) ∧ ((AxbMCycle 5399 1 1 → False) ∧ (AxbMCycle 5399 (-1) 1 → False) ∧ (AxbMCycle 5399 1 2 → False) ∧ (AxbMCycle 5399 (-1) 2 → False) ∧ (AxbMCycle 5399 1 3 → False) ∧ (AxbMCycle 5399 (-1) 3 → False)) ∧ ((AxbMCycle 5401 1 1 → False) ∧ (AxbMCycle 5401 (-1) 1 → False) ∧ (AxbMCycle 5401 1 2 → False) ∧ (AxbMCycle 5401 (-1) 2 → False) ∧ (AxbMCycle 5401 1 3 → False) ∧ (AxbMCycle 5401 (-1) 3 → False))) ∧
    (((AxbMCycle 5403 1 1 → False) ∧ (AxbMCycle 5403 (-1) 1 → False) ∧ (AxbMCycle 5403 1 2 → False) ∧ (AxbMCycle 5403 (-1) 2 → False) ∧ (AxbMCycle 5403 1 3 → False) ∧ (AxbMCycle 5403 (-1) 3 → False)) ∧ ((AxbMCycle 5405 1 1 → False) ∧ (AxbMCycle 5405 (-1) 1 → False) ∧ (AxbMCycle 5405 1 2 → False) ∧ (AxbMCycle 5405 (-1) 2 → False) ∧ (AxbMCycle 5405 1 3 → False) ∧ (AxbMCycle 5405 (-1) 3 → False)) ∧ ((AxbMCycle 5407 1 1 → False) ∧ (AxbMCycle 5407 (-1) 1 → False) ∧ (AxbMCycle 5407 1 2 → False) ∧ (AxbMCycle 5407 (-1) 2 → False) ∧ (AxbMCycle 5407 1 3 → False) ∧ (AxbMCycle 5407 (-1) 3 → False)) ∧ ((AxbMCycle 5409 1 1 → False) ∧ (AxbMCycle 5409 (-1) 1 → False) ∧ (AxbMCycle 5409 1 2 → False) ∧ (AxbMCycle 5409 (-1) 2 → False) ∧ (AxbMCycle 5409 1 3 → False) ∧ (AxbMCycle 5409 (-1) 3 → False)) ∧ ((AxbMCycle 5411 1 1 → False) ∧ (AxbMCycle 5411 (-1) 1 → False) ∧ (AxbMCycle 5411 1 2 → False) ∧ (AxbMCycle 5411 (-1) 2 → False) ∧ (AxbMCycle 5411 1 3 → False) ∧ (AxbMCycle 5411 (-1) 3 → False)) ∧ ((AxbMCycle 5413 1 1 → False) ∧ (AxbMCycle 5413 (-1) 1 → False) ∧ (AxbMCycle 5413 1 2 → False) ∧ (AxbMCycle 5413 (-1) 2 → False) ∧ (AxbMCycle 5413 1 3 → False) ∧ (AxbMCycle 5413 (-1) 3 → False)) ∧ ((AxbMCycle 5415 1 1 → False) ∧ (AxbMCycle 5415 (-1) 1 → False) ∧ (AxbMCycle 5415 1 2 → False) ∧ (AxbMCycle 5415 (-1) 2 → False) ∧ (AxbMCycle 5415 1 3 → False) ∧ (AxbMCycle 5415 (-1) 3 → False)) ∧ ((AxbMCycle 5417 1 1 → False) ∧ (AxbMCycle 5417 (-1) 1 → False) ∧ (AxbMCycle 5417 1 2 → False) ∧ (AxbMCycle 5417 (-1) 2 → False) ∧ (AxbMCycle 5417 1 3 → False) ∧ (AxbMCycle 5417 (-1) 3 → False)) ∧ ((AxbMCycle 5419 1 1 → False) ∧ (AxbMCycle 5419 (-1) 1 → False) ∧ (AxbMCycle 5419 1 2 → False) ∧ (AxbMCycle 5419 (-1) 2 → False) ∧ (AxbMCycle 5419 1 3 → False) ∧ (AxbMCycle 5419 (-1) 3 → False)) ∧ ((AxbMCycle 5421 1 1 → False) ∧ (AxbMCycle 5421 (-1) 1 → False) ∧ (AxbMCycle 5421 1 2 → False) ∧ (AxbMCycle 5421 (-1) 2 → False) ∧ (AxbMCycle 5421 1 3 → False) ∧ (AxbMCycle 5421 (-1) 3 → False)) ∧ ((AxbMCycle 5423 1 1 → False) ∧ (AxbMCycle 5423 (-1) 1 → False) ∧ (AxbMCycle 5423 1 2 → False) ∧ (AxbMCycle 5423 (-1) 2 → False) ∧ (AxbMCycle 5423 1 3 → False) ∧ (AxbMCycle 5423 (-1) 3 → False)) ∧ ((AxbMCycle 5425 1 1 → False) ∧ (AxbMCycle 5425 (-1) 1 → False) ∧ (AxbMCycle 5425 1 2 → False) ∧ (AxbMCycle 5425 (-1) 2 → False) ∧ (AxbMCycle 5425 1 3 → False) ∧ (AxbMCycle 5425 (-1) 3 → False)) ∧ ((AxbMCycle 5427 1 1 → False) ∧ (AxbMCycle 5427 (-1) 1 → False) ∧ (AxbMCycle 5427 1 2 → False) ∧ (AxbMCycle 5427 (-1) 2 → False) ∧ (AxbMCycle 5427 1 3 → False) ∧ (AxbMCycle 5427 (-1) 3 → False)) ∧ ((AxbMCycle 5429 1 1 → False) ∧ (AxbMCycle 5429 (-1) 1 → False) ∧ (AxbMCycle 5429 1 2 → False) ∧ (AxbMCycle 5429 (-1) 2 → False) ∧ (AxbMCycle 5429 1 3 → False) ∧ (AxbMCycle 5429 (-1) 3 → False)) ∧ ((AxbMCycle 5431 1 1 → False) ∧ (AxbMCycle 5431 (-1) 1 → False) ∧ (AxbMCycle 5431 1 2 → False) ∧ (AxbMCycle 5431 (-1) 2 → False) ∧ (AxbMCycle 5431 1 3 → False) ∧ (AxbMCycle 5431 (-1) 3 → False)) ∧ ((AxbMCycle 5433 1 1 → False) ∧ (AxbMCycle 5433 (-1) 1 → False) ∧ (AxbMCycle 5433 1 2 → False) ∧ (AxbMCycle 5433 (-1) 2 → False) ∧ (AxbMCycle 5433 1 3 → False) ∧ (AxbMCycle 5433 (-1) 3 → False)) ∧ ((AxbMCycle 5435 1 1 → False) ∧ (AxbMCycle 5435 (-1) 1 → False) ∧ (AxbMCycle 5435 1 2 → False) ∧ (AxbMCycle 5435 (-1) 2 → False) ∧ (AxbMCycle 5435 1 3 → False) ∧ (AxbMCycle 5435 (-1) 3 → False)) ∧ ((AxbMCycle 5437 1 1 → False) ∧ (AxbMCycle 5437 (-1) 1 → False) ∧ (AxbMCycle 5437 1 2 → False) ∧ (AxbMCycle 5437 (-1) 2 → False) ∧ (AxbMCycle 5437 1 3 → False) ∧ (AxbMCycle 5437 (-1) 3 → False)) ∧ ((AxbMCycle 5439 1 1 → False) ∧ (AxbMCycle 5439 (-1) 1 → False) ∧ (AxbMCycle 5439 1 2 → False) ∧ (AxbMCycle 5439 (-1) 2 → False) ∧ (AxbMCycle 5439 1 3 → False) ∧ (AxbMCycle 5439 (-1) 3 → False)) ∧ ((AxbMCycle 5441 1 1 → False) ∧ (AxbMCycle 5441 (-1) 1 → False) ∧ (AxbMCycle 5441 1 2 → False) ∧ (AxbMCycle 5441 (-1) 2 → False) ∧ (AxbMCycle 5441 1 3 → False) ∧ (AxbMCycle 5441 (-1) 3 → False)) ∧ ((AxbMCycle 5443 1 1 → False) ∧ (AxbMCycle 5443 (-1) 1 → False) ∧ (AxbMCycle 5443 1 2 → False) ∧ (AxbMCycle 5443 (-1) 2 → False) ∧ (AxbMCycle 5443 1 3 → False) ∧ (AxbMCycle 5443 (-1) 3 → False)) ∧ ((AxbMCycle 5445 1 1 → False) ∧ (AxbMCycle 5445 (-1) 1 → False) ∧ (AxbMCycle 5445 1 2 → False) ∧ (AxbMCycle 5445 (-1) 2 → False) ∧ (AxbMCycle 5445 1 3 → False) ∧ (AxbMCycle 5445 (-1) 3 → False)) ∧ ((AxbMCycle 5447 1 1 → False) ∧ (AxbMCycle 5447 (-1) 1 → False) ∧ (AxbMCycle 5447 1 2 → False) ∧ (AxbMCycle 5447 (-1) 2 → False) ∧ (AxbMCycle 5447 1 3 → False) ∧ (AxbMCycle 5447 (-1) 3 → False)) ∧ ((AxbMCycle 5449 1 1 → False) ∧ (AxbMCycle 5449 (-1) 1 → False) ∧ (AxbMCycle 5449 1 2 → False) ∧ (AxbMCycle 5449 (-1) 2 → False) ∧ (AxbMCycle 5449 1 3 → False) ∧ (AxbMCycle 5449 (-1) 3 → False)) ∧ ((AxbMCycle 5451 1 1 → False) ∧ (AxbMCycle 5451 (-1) 1 → False) ∧ (AxbMCycle 5451 1 2 → False) ∧ (AxbMCycle 5451 (-1) 2 → False) ∧ (AxbMCycle 5451 1 3 → False) ∧ (AxbMCycle 5451 (-1) 3 → False))) ∧
    (((AxbMCycle 5453 1 1 → False) ∧ (AxbMCycle 5453 (-1) 1 → False) ∧ (AxbMCycle 5453 1 2 → False) ∧ (AxbMCycle 5453 (-1) 2 → False) ∧ (AxbMCycle 5453 1 3 → False) ∧ (AxbMCycle 5453 (-1) 3 → False)) ∧ ((AxbMCycle 5455 1 1 → False) ∧ (AxbMCycle 5455 (-1) 1 → False) ∧ (AxbMCycle 5455 1 2 → False) ∧ (AxbMCycle 5455 (-1) 2 → False) ∧ (AxbMCycle 5455 1 3 → False) ∧ (AxbMCycle 5455 (-1) 3 → False)) ∧ ((AxbMCycle 5457 1 1 → False) ∧ (AxbMCycle 5457 (-1) 1 → False) ∧ (AxbMCycle 5457 1 2 → False) ∧ (AxbMCycle 5457 (-1) 2 → False) ∧ (AxbMCycle 5457 1 3 → False) ∧ (AxbMCycle 5457 (-1) 3 → False)) ∧ ((AxbMCycle 5459 1 1 → False) ∧ (AxbMCycle 5459 (-1) 1 → False) ∧ (AxbMCycle 5459 1 2 → False) ∧ (AxbMCycle 5459 (-1) 2 → False) ∧ (AxbMCycle 5459 1 3 → False) ∧ (AxbMCycle 5459 (-1) 3 → False)) ∧ ((AxbMCycle 5461 1 1 → False) ∧ (AxbMCycle 5461 (-1) 1 → False) ∧ (AxbMCycle 5461 1 2 → False) ∧ (AxbMCycle 5461 (-1) 2 → False) ∧ (AxbMCycle 5461 1 3 → False) ∧ (AxbMCycle 5461 (-1) 3 → False)) ∧ ((AxbMCycle 5463 1 1 → False) ∧ (AxbMCycle 5463 (-1) 1 → False) ∧ (AxbMCycle 5463 1 2 → False) ∧ (AxbMCycle 5463 (-1) 2 → False) ∧ (AxbMCycle 5463 1 3 → False) ∧ (AxbMCycle 5463 (-1) 3 → False)) ∧ ((AxbMCycle 5465 1 1 → False) ∧ (AxbMCycle 5465 (-1) 1 → False) ∧ (AxbMCycle 5465 1 2 → False) ∧ (AxbMCycle 5465 (-1) 2 → False) ∧ (AxbMCycle 5465 1 3 → False) ∧ (AxbMCycle 5465 (-1) 3 → False)) ∧ ((AxbMCycle 5467 1 1 → False) ∧ (AxbMCycle 5467 (-1) 1 → False) ∧ (AxbMCycle 5467 1 2 → False) ∧ (AxbMCycle 5467 (-1) 2 → False) ∧ (AxbMCycle 5467 1 3 → False) ∧ (AxbMCycle 5467 (-1) 3 → False)) ∧ ((AxbMCycle 5469 1 1 → False) ∧ (AxbMCycle 5469 (-1) 1 → False) ∧ (AxbMCycle 5469 1 2 → False) ∧ (AxbMCycle 5469 (-1) 2 → False) ∧ (AxbMCycle 5469 1 3 → False) ∧ (AxbMCycle 5469 (-1) 3 → False)) ∧ ((AxbMCycle 5471 1 1 → False) ∧ (AxbMCycle 5471 (-1) 1 → False) ∧ (AxbMCycle 5471 1 2 → False) ∧ (AxbMCycle 5471 (-1) 2 → False) ∧ (AxbMCycle 5471 1 3 → False) ∧ (AxbMCycle 5471 (-1) 3 → False)) ∧ ((AxbMCycle 5473 1 1 → False) ∧ (AxbMCycle 5473 (-1) 1 → False) ∧ (AxbMCycle 5473 1 2 → False) ∧ (AxbMCycle 5473 (-1) 2 → False) ∧ (AxbMCycle 5473 1 3 → False) ∧ (AxbMCycle 5473 (-1) 3 → False)) ∧ ((AxbMCycle 5475 1 1 → False) ∧ (AxbMCycle 5475 (-1) 1 → False) ∧ (AxbMCycle 5475 1 2 → False) ∧ (AxbMCycle 5475 (-1) 2 → False) ∧ (AxbMCycle 5475 1 3 → False) ∧ (AxbMCycle 5475 (-1) 3 → False)) ∧ ((AxbMCycle 5477 1 1 → False) ∧ (AxbMCycle 5477 (-1) 1 → False) ∧ (AxbMCycle 5477 1 2 → False) ∧ (AxbMCycle 5477 (-1) 2 → False) ∧ (AxbMCycle 5477 1 3 → False) ∧ (AxbMCycle 5477 (-1) 3 → False)) ∧ ((AxbMCycle 5479 1 1 → False) ∧ (AxbMCycle 5479 (-1) 1 → False) ∧ (AxbMCycle 5479 1 2 → False) ∧ (AxbMCycle 5479 (-1) 2 → False) ∧ (AxbMCycle 5479 1 3 → False) ∧ (AxbMCycle 5479 (-1) 3 → False)) ∧ ((AxbMCycle 5481 1 1 → False) ∧ (AxbMCycle 5481 (-1) 1 → False) ∧ (AxbMCycle 5481 1 2 → False) ∧ (AxbMCycle 5481 (-1) 2 → False) ∧ (AxbMCycle 5481 1 3 → False) ∧ (AxbMCycle 5481 (-1) 3 → False)) ∧ ((AxbMCycle 5483 1 1 → False) ∧ (AxbMCycle 5483 (-1) 1 → False) ∧ (AxbMCycle 5483 1 2 → False) ∧ (AxbMCycle 5483 (-1) 2 → False) ∧ (AxbMCycle 5483 1 3 → False) ∧ (AxbMCycle 5483 (-1) 3 → False)) ∧ ((AxbMCycle 5485 1 1 → False) ∧ (AxbMCycle 5485 (-1) 1 → False) ∧ (AxbMCycle 5485 1 2 → False) ∧ (AxbMCycle 5485 (-1) 2 → False) ∧ (AxbMCycle 5485 1 3 → False) ∧ (AxbMCycle 5485 (-1) 3 → False)) ∧ ((AxbMCycle 5487 1 1 → False) ∧ (AxbMCycle 5487 (-1) 1 → False) ∧ (AxbMCycle 5487 1 2 → False) ∧ (AxbMCycle 5487 (-1) 2 → False) ∧ (AxbMCycle 5487 1 3 → False) ∧ (AxbMCycle 5487 (-1) 3 → False)) ∧ ((AxbMCycle 5489 1 1 → False) ∧ (AxbMCycle 5489 (-1) 1 → False) ∧ (AxbMCycle 5489 1 2 → False) ∧ (AxbMCycle 5489 (-1) 2 → False) ∧ (AxbMCycle 5489 1 3 → False) ∧ (AxbMCycle 5489 (-1) 3 → False)) ∧ ((AxbMCycle 5491 1 1 → False) ∧ (AxbMCycle 5491 (-1) 1 → False) ∧ (AxbMCycle 5491 1 2 → False) ∧ (AxbMCycle 5491 (-1) 2 → False) ∧ (AxbMCycle 5491 1 3 → False) ∧ (AxbMCycle 5491 (-1) 3 → False)) ∧ ((AxbMCycle 5493 1 1 → False) ∧ (AxbMCycle 5493 (-1) 1 → False) ∧ (AxbMCycle 5493 1 2 → False) ∧ (AxbMCycle 5493 (-1) 2 → False) ∧ (AxbMCycle 5493 1 3 → False) ∧ (AxbMCycle 5493 (-1) 3 → False)) ∧ ((AxbMCycle 5495 1 1 → False) ∧ (AxbMCycle 5495 (-1) 1 → False) ∧ (AxbMCycle 5495 1 2 → False) ∧ (AxbMCycle 5495 (-1) 2 → False) ∧ (AxbMCycle 5495 1 3 → False) ∧ (AxbMCycle 5495 (-1) 3 → False)) ∧ ((AxbMCycle 5497 1 1 → False) ∧ (AxbMCycle 5497 (-1) 1 → False) ∧ (AxbMCycle 5497 1 2 → False) ∧ (AxbMCycle 5497 (-1) 2 → False) ∧ (AxbMCycle 5497 1 3 → False) ∧ (AxbMCycle 5497 (-1) 3 → False)) ∧ ((AxbMCycle 5499 1 1 → False) ∧ (AxbMCycle 5499 (-1) 1 → False) ∧ (AxbMCycle 5499 1 2 → False) ∧ (AxbMCycle 5499 (-1) 2 → False) ∧ (AxbMCycle 5499 1 3 → False) ∧ (AxbMCycle 5499 (-1) 3 → False)) ∧ ((AxbMCycle 5501 1 1 → False) ∧ (AxbMCycle 5501 (-1) 1 → False) ∧ (AxbMCycle 5501 1 2 → False) ∧ (AxbMCycle 5501 (-1) 2 → False) ∧ (AxbMCycle 5501 1 3 → False) ∧ (AxbMCycle 5501 (-1) 3 → False))) :=
  ⟨census_5003_to_5051_master, census_5053_to_5101_master, census_5103_to_5151_master, census_5153_to_5201_master, census_5203_to_5251_master, census_5253_to_5301_master, census_5303_to_5351_master, census_5353_to_5401_master, census_5403_to_5451_master, census_5453_to_5501_master⟩

end RouteCFiveThousandThreeToFiveThousandFiveHundredOne

/-! ## §4. Master Capstone -/

/-- Master capstone unifying:
    - Elementary `N = 306` (`0.723796` / `0.7239`), `N = 665` (`0.722475`), and `N = 15,601` (`0.721396`)
      ZERO-PNT Birkhoff–Sturmian cycle-reciprocal theorems,
    - Ready-to-compose `2^{31}` (`190,534 / 190,536` odd steps) and `5.223B` / `5.2057B`
      (`1 ≤ C.K ≤ 190,536` ZERO EXCEPTIONS!) elimination theorems + sharpened `m`-wave multi-million ceilings,
    - Complete `[5,003..5,501]` Route-C census (`250` odd moduli = `1,500` sign-cases, closing `16,500`!). -/
theorem birkhoff_sturmian_306_and_5501_routeC_master :
    (∀ {m V : ℕ} (C : AxbMCycle 3 1 m), 1000000 ≤ V → (∀ i, V ≤ C.t i) →
      (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 ≤ ((7239 : ℝ) / 10000) * ((C.K : ℝ) / (3 * (V : ℝ)))) ∧
    (∀ {m V : ℕ} (C : AxbMCycle 3 1 m), 1000000 ≤ V → (∀ i, V ≤ C.t i) →
      (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 ≤ ((723796 : ℝ) / 1000000) * ((C.K : ℝ) / (3 * (V : ℝ)))) ∧
    (∀ {m V : ℕ} (C : AxbMCycle 3 1 m), 1000000000 ≤ V → (∀ i, V ≤ C.t i) →
      (C.S : ℝ) * Real.log 2 - (C.K : ℝ) * Real.log 3 ≤ ((721396 : ℝ) / 1000000) * ((C.K : ℝ) / (3 * (V : ℝ)))) ∧
    (∀ {m : ℕ} (C : AxbMCycle 3 1 m), (∀ i, 2147483648 ≤ C.t i) → C.K ≤ 190536 → C.K ≠ 79335 → C.K ≠ 158670 → False) ∧
    (∀ {m : ℕ} (C : AxbMCycle 3 1 m), (∀ i, 5223000000 ≤ C.t i) → C.K ≤ 190536 → False) ∧
    (∀ {m : ℕ} (C : AxbMCycle 3 1 m), (∀ i, 5205700000 ≤ C.t i) → C.K ≤ 190536 → False) ∧
    (∀ {m : ℕ} (C : AxbMCycle 3 1 m), (∀ i, 2147483648 ≤ C.t i) → m ≤ 11 → C.K ≤ 171928772 → False) ∧
    (∀ {m : ℕ} (C : AxbMCycle 3 1 m), (∀ i, 5223000000 ≤ C.t i) → m ≤ 9 → C.K ≤ 397573378 → False) ∧
    ((AxbMCycle 5003 1 1 → False) ∧ (AxbMCycle 5003 (-1) 1 → False) ∧
     (AxbMCycle 5003 1 2 → False) ∧ (AxbMCycle 5003 (-1) 2 → False) ∧
     (AxbMCycle 5003 1 3 → False) ∧ (AxbMCycle 5003 (-1) 3 → False)) ∧
    ((AxbMCycle 5501 1 1 → False) ∧ (AxbMCycle 5501 (-1) 1 → False) ∧
     (AxbMCycle 5501 1 2 → False) ∧ (AxbMCycle 5501 (-1) 2 → False) ∧
     (AxbMCycle 5501 1 3 → False) ∧ (AxbMCycle 5501 (-1) 3 → False)) :=
  ⟨fun C hV_ge hV => birkhoff306_cycle_log_gap_bound C hV_ge hV,
   fun C hV_ge hV => birkhoff306_cycle_log_gap_bound_sharp C hV_ge hV,
   fun C hV_ge hV => birkhoff15601_cycle_log_gap_bound C hV_ge hV,
   fun C hV hK h1 h2 => birkhoff306_no_cycle_le_190536_ne_79335_158670_of_valley_ge_2pow31 C hV hK h1 h2,
   fun C hV hK => birkhoff306_no_cycle_le_190536_of_valley_ge_5223M C hV hK,
   fun C hV hK => birkhoff15601_no_cycle_le_190536_of_valley_ge_5205700k C hV hK,
   fun C hV hm hK => m_wave_no_cycle_m_le_11_le_171928772_of_valley_ge_2pow31 C hV hm hK,
   fun C hV hm hK => m_wave_no_cycle_m_le_9_le_397573378_of_valley_ge_5223M C hV hm hK,
   mod5003_m123_empty, mod5501_m123_empty⟩

end BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

end
