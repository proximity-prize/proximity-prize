import ProximityPrize.SubmissionBinaryLower.LightIdentity54
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option Elab.async false
set_option linter.all false
private def _x0 (a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def _x2 (a s1 d1 s2 d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 s1)) (Nat.shiftLeft d2 s2)
private def _xL (a k s d:Nat):Nat:=Nat.xor (Nat.shiftLeft a k) (Nat.shiftLeft d s)
private def _xR (a k s d:Nat):Nat:=Nat.xor (Nat.shiftRight a k) (Nat.shiftLeft d s)
private def _h0:=0x12350b2f022e26271e25161f131c06190b180610060f060a3c01
private def _h1:=0x1237263626340b2f022e262a1e25161f131c06190b180610060f060a26023c01
private def _h2:=0x123626340b2f022e262a1e25161f131c06190b182c150610060f060b52023c01
private def _h3:=0x8350a3109300a2f022e092b09281425141f131c141b0a1801160215021409130b10060f060a14083c01
private def _h4:=0x2437263626341330292f042e262d13283c25521f1f1929180c100c0f0c0a130726027801
private def _h5:=0x243626341330292f042e262d13283c25521f1f19291832150c100c0f0c0b130758027801
private def _h6:=0x2435162f042e4c273c252c1f151e011d261c1618011617100c0f0c0a7801
private def _h7:=0x48352c2f082e98277825581f2a1e4c1c011a2c182d10180f180af001
private def _h8:=0x168ddd0d8e8c10cbc28b928b424a4e8945c8d708a187d0c613041303e283448307828e81c04502865c0301027401
private def _h9:=0x34366e35ac3358311f2f062e6e2d392858253e1f041b1f18581604153e10120f120a0408b401
private def _ha:=0x1b0df90da60d098c1a0bc30b898b260aad097407c9874dc65a06098484440903c9029301f900805a0281
private def _hb:=0x1b0da60d098c1a0bc30b898b260aad097407c9874dc65a060042029526121110240f240b4c0701ec0a0805a0281
private def _hc:=0x2437162f042e4c273c252c1f161e261c0119161817100c0f0c0a7801
private def _hd:=0x4837016c0adb50d407102b4f0332c30082e712c01c40aa9a8a5e0941c79c475c4481c44603c6029141c05b0282f001
private def _he:=0x123602353c340233022e0b2c3e2a01291e250b1e0a1d091c15162e150b120b10060f060b56023c01
private def _hf:=0x6d3a01680ae005a02b70c3201680ab6d0a004950082d0788070043029820122010240c4107040301f40a0805a0281
private def _hg:=0x273b2c3a2c381634263304322c31162b3c2803254c21161b261a0c0b13080c032c027801
private def _hh:=0x273a2c381634263304322c31162b3c2803254c21161b261a38180c0c13080c0364027801
private def _hi:=0x273b583a5838583710330432582d3c28032520212c1e101a0c0b03070c0358027801
private def _hj:=0x273a5838583710330432582d3c28032520212c1e101a64180c0c03070c03bc027801
private def _hk:=0x240013d0134012c012901120108
private def _hl:=0x240013b012b0128012001110107
private def _hm:=0x1d4e6a8e0bcd17ccc30caa8c498bd54aed0a02496f884987d3079086d7c69785c98544c48902c900c05a0281
private def _hn:=0x1d4e480e0c0cc30c880c440afa0aad0a0249580850081d078c0688048902c241c900c05a0281
private def _ho:=0x273a1039783810370432882d082c3c28082703251020441e74180c0c13070c03dc027801
private def _hp:=0x123b283a02393e383c3702323e2d012c1e280b201f1e051c06120610060b0b0728023c01
private def _hq:=0x743e043d023921330632012c742a202842212020211a22121210020d120bb401
private def _hr:=0x273ba43a4c3978384c37103404323130c42d262c3c2803250b20311f31140b130c0b1e080c03a4027801
private def _hs:=0x103f043e123b143a02380a340d3302321231012b0e28042610241a21041f081e0d1a04150e10180e060b0608300610031c01
private def _ht:=0x24391633043213304c2a3c282c210c1b161a131813130c110c0f0c0a13077801
private def _hu:=0x6d3be83a01680ae005a02b70c325a3001680ab6d0a00495008080716861684c8044803c9028641c100fa00805a0281
private def _hv:=0x120ef70e910e7c0e110dc20c934c004d02ad222c78280a272c204d184d131811180f180a2107dc02f001
private def _hw:=0x483a4439f038443708324d3001340ab488b1e0a0289cb0813463d05d344c6044603c602c841c0740282f001
private def _hx:=0x273a4c38103304324c310330262b0c2a3c28032520210520311f101a34180c1703131b110c0b0c030c027801
private def _hy:=0x5040283b103a103908340233142e0e2c1c2803260c240421141f021a14130410060f120d1c0c1c0724060c0301021800
private def _hz:=0x4410e3b143a0a340d3302320a31032c0a28042610241a210d1a1011100f1a0d060c060a0a07340610031401
private def _hA:=0x4c415e3b543a2a382a34153302326a31152b2a28102640242a21151a3a0d060a2a077406400304025401
private def _hB:=0x29ce540dee0d6b0d210cc90c940c780ac05902a81b2501080a8405c029d841ab81818175c116c0a01700a22441db00c10e0281
private def _hC:=0x683adc3901220ade78d424d0b0cc30cb70c5ecae9ca0249560846874b06a7860205d3c4490286820900c05a0281
private def _hD:=0x2735102f042e162c58283c260323201f1019161716130c0b13080c037801
private def _hE:=0x240dc04c02b601840ad0a8c0b8bc40b984b006102abf0265c1f2e1d2e198f1761135c113010300b370801300a080780281
private def _hF:=0x120d910d404d02b4f033082e4d2c01340aac88a9e0982894b079345fd059344c60446040603084200740282f001
private def _hG:=0x3636023574347233212f062e1d2c742b012a5a26421f201e21191d1786161d1322111210120c1d08fa02b401
private def _hH:=0x4837dc36443501340ad3c0cc20b934b004d02ab222a78260a252c1e4d174d1318111810180b2108dc02f001
private def _hI:=0x27375834102f042e582d2c293c260323201f2c1d161a10192c1716110c0b03070c037801
private def _hJ:=0x27357834042e782d3c293c260323101e4c1d161a4c17201626110c0b13070c037801
private def _hK:=0x2737a4364c3578344c331030042e312cc42b262a3c2603230b1e311d31130b120c0b1e080c03a4027801
private def _hL:=0x9cd930d5e0d130cc40c010b8c4b310ac98a8f0980c8c2c78c4769058c44c2c48302c7820300c05202827801
private def _hM:=0x243678341630042e1e2c782b3c26171a1e1758161e1317110c100c0c0808a4027801
private def _hN:=0x120db50d7c0d350ccb0c020b9c4b007102ab6a2a7826071e711d01840a59c44c1c486040603114200bc0282f001
private def _hO:=0x6372c330430042e162b1e28041f2c1d0d1c171b2c1704130a110c100c0b3c09040810037801
private def _hP:=0x6371c330430082e0e2b1e2808201c1d0b1c0f1b08182c1708130c110c100c0b3c0920037801
private def _hQ:=0x243926382636133229310430262f132b3c2852211f1b291a0c110c100c0b130826027801
private def _hR:=0x24382636133229310430262f132b3c2852211f1b291a32170c110c100c0c130858027801
private def _hS:=0x24384c36163104304c2f262b3c282c21131c1f1b161a0c170c110c100c0c0c027801
private def _hT:=0x63716330430162b1e28081e2c1d171b16182c1717110c100c0b3c0910037801
private def _hU:=0x34386e3602331f3106306e2f392b58283e21561f041d1f1a58180e173e111210120c04090a02b401
private def _hV:=0x80dc70c430c098b9a0a0e08498804c70446c70689861305c984c90449040902e6026600c05a0281
private def _hW:=0x273958387836103204301e2e782d3c280325081b1e181e1308110c0b0b080c0458027801
private def _hX:=0x27387836103204301e2e782d3c280325081b1e1864171e1308110c0c0b080c04bc027801
private def _hY:=0x1239263826360b310230262d1e281621131e061b0b1a06110610060b26023c01
private def _hZ:=0x2438783616320430162e782d3c28101e171b16185817161317110c100c0ca4027801
private def _h00:=0x168e407e82b8013c0adc04b02b6013c0ad428c268b809a02ad9e2c9628332737209a1f9a132f121e101e0b630801fa0a0804b0281
private def _h01:=0xd8e7f0e228de98da28d468c81cc418c130b804c02ad452c5a280e210e204c1f071a4c131210120b3208fc02b401
private def _h02:=0xd8e228de98da28d468c81cc418c130b804c02ad452c5a280e210e204c1f071a010e0a5d304c48404830c8200828282b401
private def _h03:=0x1c3962363433193106303e2f4b2b6428092624233221341d321c191a2217360f120c34096c0624050202fc01
private def _h04:=0x243950380437783604350430162e7c2d022c3c281620161f121e151c161301110c100c0b50027801
private def _h05:=0x48399838ec36023108303b2eec2d782804212a202c1f021a67183b132e111810180b11089802f001
private def _h06:=0x120e3b0d808c420c0ecbbb0b5e0a01084a880b07c08699c62c05cec4cb8446040603044200520282f001
private def _h07:=0x243804377836043504301f2e7c2d022c3c281620141f33185c171f1316110c100c0c0908ac027801
private def _h08:=0x123826350b30022f262e132a1e2716201e1f1d1a0b1915110610060b3c01
private def _h09:=0x1238283702363c350234022f0b2d3e2c012b1e270b1f091d051b0b170b1306110610060b28023c01
namespace ProximityPrize.SubmissionBinaryLower.LossECutSum
open Int.Internal.Linear
open Lean (RArray)

abbrev Vec := ℕ → ℤ
abbrev LinearForm := Vec → ℤ
def tailS (x : Vec) : Vec := fun i => x (i + 1)

inductive Fits (base : ℤ) : ℤ → ℤ → LinearForm → Prop
  | done {r : ℤ} (h : 0 ≤ r) : Fits base 0 r (fun _ => 0)
  | put {p r : ℤ} {f : LinearForm} (a : ℤ) (ha : |a| ≤ r) (h : Fits base p r f) :
      Fits base (a + base * p) r (fun x => a * x 0 + f (tailS x))

theorem Fits.nonnegative {base p r f} (u : Fits base p r f) : 0 ≤ r := by
  cases u with
  | done h => exact h
  | put a ha => exact (abs_nonneg _).trans ha

theorem Fits.weaken {base p r s f} (u : Fits base p r f) (h : r ≤ s) : Fits base p s f := by
  induction u with
  | done hn => exact .done (hn.trans h)
  | put a ha _ ih => exact .put a (ha.trans h) (ih h)

theorem Fits.total {base p q r t f g} (u : Fits base p r f) (v : Fits base q t g) :
    Fits base (p + q) (r + t) (fun x => f x + g x) := by
  induction u generalizing q g t with
  | done h =>
    simp only [zero_add]
    exact v.weaken (le_add_of_nonneg_left h)
  | @put p r f a ha u ih =>
    cases v with
    | done ht =>
      simp only [add_zero]
      exact (Fits.put a ha u).weaken (le_add_of_nonneg_right ht)
    | @put q t g b hb v =>
      have h := Fits.put (a + b) ((abs_add_le a b).trans (add_le_add ha hb)) (ih v)
      rw [show a + base * p + (b + base * q) = a + b + base * (p + q) by ring]
      convert h using 1
      funext x
      ring

theorem Fits.scale {base p r f} (k : ℤ) (u : Fits base p r f) :
    Fits base (k * p) (|k| * r) (fun x => k * f x) := by
  induction u with
  | done h =>
    simp only [mul_zero]
    exact .done (mul_nonneg (abs_nonneg _) h)
  | @put p r f a ha _ ih =>
    have h := Fits.put (k * a) (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)) ih
    rw [show k * (a + base * p) = k * a + base * (k * p) by ring]
    convert h using 1
    funext x
    ring

theorem Fits.zero {base p r f} (hb : 0 < base) (u : Fits base p r f)
    (bound : r < base) (balance : p = 0) (x : Vec) : f x = 0 := by
  induction u generalizing x with
  | done => rfl
  | @put p r f a ha _ ih =>
    have t := abs_lt.mp (lt_of_le_of_lt ha bound)
    have hp : p = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : p ≤ -1 := by omega
        nlinarith
      · have : 1 ≤ p := by omega
        nlinarith
    have ha0 : a = 0 := by rw [hp, mul_zero, add_zero] at balance; exact balance
    simp only [ha0, zero_mul, zero_add]
    exact ih bound hp _

structure Code where
  val : ℤ
  rad : ℤ

def coeff (base : ℤ) (i : ℕ) : Code := ⟨base ^ i, 1⟩
def inc (u v : Code) : Code := ⟨u.val + v.val, u.rad + v.rad⟩
def mul (a : ℤ) (u : Code) : Code := ⟨a * u.val, |a| * u.rad⟩
def atom (n : ℤ) : Code := ⟨n, |n|⟩
def diff (u v : Code) : Code := ⟨u.val - v.val, u.rad + v.rad⟩

abbrev HasCode (base : ℤ) (q : Code) (f : LinearForm) := Fits base q.val q.rad f

theorem coeff_ok (base : ℤ) (i : ℕ) : HasCode base (coeff base i) (fun x => x i) := by
  induction i with
  | zero =>
    have a := Fits.put (base := base) 1 (show |(1 : ℤ)| ≤ 1 by decide) (.done (by decide))
    simpa [HasCode, coeff] using a
  | succ i ih =>
    have a := Fits.put (base := base) 0 (show |(0 : ℤ)| ≤ (coeff base i).rad by simp [coeff]) ih
    simpa [HasCode, coeff, tailS, pow_succ'] using a

theorem atom_ok (base : ℤ) (n : ℤ) : HasCode base (atom n) (fun x => n * x 0) := by
  have a := Fits.put (base := base) n (le_refl |n|) (.done (abs_nonneg n))
  simpa [HasCode, atom] using a

theorem inc_ok {base u v f g} (a : HasCode base u f) (b : HasCode base v g) :
    HasCode base (inc u v) (fun x => f x + g x) := a.total b

theorem mul_ok {base u f} (k : ℤ) (a : HasCode base u f) :
    HasCode base (mul k u) (fun x => k * f x) := a.scale k

theorem diff_ok {base u v f g} (a : HasCode base u f) (b : HasCode base v g) :
    HasCode base (diff u v) (fun x => f x - g x) := by
  have c := a.total (b.scale (-1))
  simpa [HasCode, diff, sub_eq_add_neg] using c

def form (e : Expr) : LinearForm
  | x => match e with
    | .num k => k * x 0
    | .var i => x (i + 1)
    | .add a b => form a x + form b x
    | .sub a b => form a x - form b x
    | .neg a => -form a x
    | .mulL k a => k * form a x
    | .mulR a k => k * form a x

def encode (base : ℤ) : Expr → Code
  | .num k => atom k
  | .var i => coeff base (i + 1)
  | .add a b => inc (encode base a) (encode base b)
  | .sub a b => diff (encode base a) (encode base b)
  | .neg a => mul (-1) (encode base a)
  | .mulL k a => mul k (encode base a)
  | .mulR a k => mul k (encode base a)

theorem encode_ok (base : ℤ) (e : Expr) : HasCode base (encode base e) (form e) := by
  induction e with
  | num k => exact atom_ok base k
  | var i => exact coeff_ok base (i + 1)
  | add a b p q => exact inc_ok p q
  | sub a b p q => exact diff_ok p q
  | neg a p => simpa [encode, form] using mul_ok (-1) p
  | mulL k a p => exact mul_ok k p
  | mulR a k p => exact mul_ok k p

def point (c : Context) : Vec
  | 0 => 1
  | i + 1 => c.get i

theorem denote_eq (c : Context) (e : Expr) : form e (point c) = e.denote c := by
  induction e with
  | num k => simp [form, point, Expr.denote]
  | var i => rfl
  | add a b p q => simp [form, Expr.denote, p, q]
  | sub a b p q => simp [form, Expr.denote, p, q]
  | neg a p => simp [form, Expr.denote, p]
  | mulL k a p => simp [form, Expr.denote, p]
  | mulR a k p => simp [form, Expr.denote, p, mul_comm]

inductive Formula where
  | le : Expr → Expr → Formula
  | lt : Expr → Expr → Formula
  | alt : Formula → Formula → Formula
  | both : Formula → Formula → Formula

def seen (c : Context) : Formula → Prop
  | .le a b => a.denote c ≤ b.denote c
  | .lt a b => a.denote c < b.denote c
  | .alt a b => seen c a ∨ seen c b
  | .both a b => seen c a ∧ seen c b

def present (c : Context) : RArray Formula → Prop
  | .leaf f => seen c f
  | .branch _ a b => present c a ∧ present c b

structure DivSpec where
  e : Expr
  m : Expr

def divHolds (c : Context) (d : DivSpec) : Prop :=
  0 < d.m.denote c ∧ d.m.denote c ∣ d.e.denote c

def divsHold (c : Context) : RArray DivSpec → Prop
  | .leaf d => divHolds c d
  | .branch _ a b => divsHold c a ∧ divsHold c b

def Can (base : ℤ) (c : Context) (q : Code) : Prop :=
  ∃ f : LinearForm, HasCode base q f ∧ f (point c) ≤ 0

theorem zero_ok (base : ℤ) (c : Context) : Can base c ⟨0, 0⟩ :=
  ⟨fun _ => 0, .done (le_refl 0), le_refl 0⟩

theorem combine {base : ℤ} {c : Context} {u v : Code} (m : ℕ) (p : Can base c u) (q : Can base c v) :
    Can base c (inc (mul (m : ℤ) u) v) := by
  obtain ⟨f, a, s⟩ := p
  obtain ⟨g, b, t⟩ := q
  exact ⟨_, (a.scale (m : ℤ)).total b,
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) s) t⟩

theorem excess {base : ℤ} {c : Context} {x : Code} (hb : 0 < base) (p : Can base c x)
    (h1 : 0 < x.val) (h2 : x.rad + x.val < base) : False := by
  obtain ⟨f, a, u⟩ := p
  have d := diff_ok a (atom_ok base x.val)
  have small : (diff x (atom x.val)).rad < base := by
    simpa [diff, atom, abs_of_pos h1] using h2
  have eq : (diff x (atom x.val)).val = 0 := by simp [diff, atom]
  have z := d.zero hb small eq (point c)
  have m : f (point c) = x.val := by
    have : f (point c) - x.val * 1 = 0 := by simpa [point] using z
    omega
  omega

/-! Pure-Nat pre-encoded evaluation & cut/divisibility proof tree checker. -/

structure N3 where
  p : Nat
  n : Nat
  r : Nat

structure NCode where
  neg : Bool
  mag : Nat
  rad : Nat

inductive EncF where
  | atom : NCode → EncF
  | alt  : EncF → EncF → EncF
  | both : EncF → EncF → EncF

structure EncDiv where
  e : N3
  m : N3

inductive Proof where
  | sum  : Nat → Nat → Nat → Proof
  | step : Nat → Proof → Proof → Proof
  | unp  : Nat → Nat → Proof → Proof
  | cutV : Nat → Nat → Int → Proof → Proof → Proof
  | cut  : Nat → Expr → Int → Proof → Proof → Proof
  | div  : Nat → Nat → Int → Proof → Proof → Proof

noncomputable def encExpr (shift : Nat) (e : Expr) : N3 :=
  @Expr.rec (fun _ => N3)
    (fun k => @Int.casesOn (fun _ => N3) k
      (fun m => ⟨m, 0, m⟩)
      (fun m => let m' := Nat.succ m; ⟨0, m', m'⟩))
    (fun i => ⟨Nat.shiftLeft 1 (Nat.mul shift (Nat.succ i)), 0, 1⟩)
    (fun _ _ x y => @N3.casesOn (fun _ => N3) x fun xp xn xr =>
      @N3.casesOn (fun _ => N3) y fun yp yn yr =>
        ⟨Nat.add xp yp, Nat.add xn yn, Nat.add xr yr⟩)
    (fun _ _ x y => @N3.casesOn (fun _ => N3) x fun xp xn xr =>
      @N3.casesOn (fun _ => N3) y fun yp yn yr =>
        ⟨Nat.add xp yn, Nat.add xn yp, Nat.add xr yr⟩)
    (fun _ x => @N3.casesOn (fun _ => N3) x fun xp xn xr => ⟨xn, xp, xr⟩)
    (fun k _ x => @Int.casesOn (fun _ => N3) k
      (fun m => @N3.casesOn (fun _ => N3) x fun xp xn xr =>
        ⟨Nat.mul m xp, Nat.mul m xn, Nat.mul m xr⟩)
      (fun m => let m' := Nat.succ m; @N3.casesOn (fun _ => N3) x fun xp xn xr =>
        ⟨Nat.mul m' xn, Nat.mul m' xp, Nat.mul m' xr⟩))
    (fun _ k x => @Int.casesOn (fun _ => N3) k
      (fun m => @N3.casesOn (fun _ => N3) x fun xp xn xr =>
        ⟨Nat.mul m xp, Nat.mul m xn, Nat.mul m xr⟩)
      (fun m => let m' := Nat.succ m; @N3.casesOn (fun _ => N3) x fun xp xn xr =>
        ⟨Nat.mul m' xn, Nat.mul m' xp, Nat.mul m' xr⟩))
    e

noncomputable def normN3 (p n r : Nat) : NCode :=
  @Bool.casesOn (fun _ => NCode) (Nat.ble n p)
    ⟨true, Nat.sub n p, r⟩
    ⟨false, Nat.sub p n, r⟩

noncomputable def scaleN3 (k : Int) (x : N3) : N3 :=
  @Int.casesOn (fun _ => N3) k
    (fun m => @N3.casesOn (fun _ => N3) x fun xp xn xr =>
      ⟨Nat.mul m xp, Nat.mul m xn, Nat.mul m xr⟩)
    (fun m => let m' := Nat.succ m; @N3.casesOn (fun _ => N3) x fun xp xn xr =>
      ⟨Nat.mul m' xn, Nat.mul m' xp, Nat.mul m' xr⟩)

noncomputable def subN3Code (a b : N3) : NCode :=
  @N3.casesOn (fun _ => NCode) a fun ap an ar =>
    @N3.casesOn (fun _ => NCode) b fun bp bn br =>
      normN3 (Nat.add ap bn) (Nat.add an bp) (Nat.add ar br)

noncomputable def encInt (k : Int) : N3 :=
  @Int.casesOn (fun _ => N3) k
    (fun m => ⟨m, 0, m⟩)
    (fun m => let m' := Nat.succ m; ⟨0, m', m'⟩)

noncomputable def encFormula (shift : Nat) (f : Formula) : EncF :=
  @Formula.rec (fun _ => EncF)
    (fun a b => .atom (subN3Code (encExpr shift a) (encExpr shift b)))
    (fun a b => @N3.casesOn (fun _ => EncF) (encExpr shift a) fun ap an ar =>
      @N3.casesOn (fun _ => EncF) (encExpr shift b) fun bp bn br =>
        .atom (normN3 (Nat.succ (Nat.add ap bn)) (Nat.add an bp) (Nat.succ (Nat.add ar br))))
    (fun _ _ il ir => .alt il ir)
    (fun _ _ il ir => .both il ir)
    f

noncomputable def encTree (shift : Nat) (t : RArray Formula) : RArray EncF :=
  @RArray.rec Formula (fun _ => RArray EncF)
    (fun f => .leaf (encFormula shift f))
    (fun k _ _ il ir => .branch k il ir)
    t

noncomputable def encDiv (shift : Nat) (d : DivSpec) : EncDiv :=
  @DivSpec.casesOn (fun _ => EncDiv) d fun e m => ⟨encExpr shift e, encExpr shift m⟩

noncomputable def encDivTree (shift : Nat) (ds : RArray DivSpec) : RArray EncDiv :=
  @RArray.rec DivSpec (fun _ => RArray EncDiv)
    (fun d => .leaf (encDiv shift d))
    (fun k _ _ il ir => .branch k il ir)
    ds

noncomputable def rget {α : Type} (t : RArray α) (i : Nat) : α :=
  @RArray.rec α (fun _ => α)
    (fun x => x)
    (fun k _ _ il ir => @Bool.casesOn (fun _ => α) (Nat.blt i k) ir il)
    t

noncomputable def rgetC {α : Type} (t : RArray α) (i : Nat) : α :=
  @Nat.casesOn (fun _ => α) i (rget t 0) (fun j => rget t (Nat.succ j))

noncomputable def rset {α : Type} (t : RArray α) (i : Nat) (v : α) : RArray α :=
  @RArray.rec α (fun _ => RArray α)
    (fun _ => .leaf v)
    (fun k a b il ir => @Bool.casesOn (fun _ => RArray α) (Nat.blt i k) (.branch k a ir) (.branch k il b))
    t

noncomputable def pickEnc (s : Bool) (ef : EncF) : EncF :=
  @EncF.casesOn (fun _ => EncF) ef
    (fun v => .atom v)
    (fun l r => @Bool.casesOn (fun _ => EncF) s l r)
    (fun l r => .both l r)

noncomputable def fstEnc (ef : EncF) : EncF :=
  @EncF.casesOn (fun _ => EncF) ef
    (fun _ => .atom ⟨false, 0, 0⟩)
    (fun _ _ => .atom ⟨false, 0, 0⟩)
    (fun l _ => l)

noncomputable def sndEnc (ef : EncF) : EncF :=
  @EncF.casesOn (fun _ => EncF) ef
    (fun _ => .atom ⟨false, 0, 0⟩)
    (fun _ _ => .atom ⟨false, 0, 0⟩)
    (fun _ r => r)

noncomputable def projAtom (ef : EncF) : NCode :=
  @EncF.casesOn (fun _ => NCode) ef
    (fun v => v)
    (fun _ _ => ⟨false, 0, 0⟩)
    (fun _ _ => ⟨false, 0, 0⟩)

noncomputable def overNat (baseN p neg r : Nat) : Bool :=
  Nat.ble (Nat.succ neg) p && Nat.ble (Nat.succ (Nat.add r p)) (Nat.add neg baseN)

noncomputable def payLoop (baseN : Nat) (cur : RArray EncF) (b mask n : Nat) :
    Nat → Nat → Nat → Nat → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → Bool)
    (fun _ p neg r => overNat baseN p neg r)
    (fun _ ih rem p neg r =>
      let a := Nat.shiftRight (Nat.land rem mask) 8
      let idx := Nat.land rem 255
      @NCode.casesOn (fun _ => Bool) (projAtom (rgetC cur idx)) fun vn vm vr =>
        @Bool.casesOn (fun _ => Bool) vn
          (ih (Nat.shiftRight rem b) (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
          (ih (Nat.shiftRight rem b) p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))
    n

noncomputable def validEnc (shift baseN : Nat) (divs : RArray EncDiv) (p : Proof) : RArray EncF → Bool :=
  @Proof.rec (fun _ => RArray EncF → Bool)
    (fun b n k cur => payLoop baseN cur b (Nat.sub (Nat.shiftLeft 1 b) 1) n k 0 0 0)
    (fun i _ _ ihl ihr cur =>
      let old := rgetC cur i
      ihl (rset cur i (pickEnc false old)) && ihr (rset cur i (pickEnc true old)))
    (fun i j _ ih cur =>
      let old := rgetC cur i
      ih (rset (rset cur i (fstEnc old)) j (sndEnc old)))
    (fun i v k _ _ ihl ihr cur =>
      let ev : N3 := ⟨Nat.shiftLeft 1 (Nat.mul shift (Nat.succ v)), 0, 1⟩
      ihl (rset cur i (.atom (subN3Code ev (encInt k)))) &&
      ihr (rset cur i (.atom (subN3Code (encInt (Int.add k 1)) ev))))
    (fun i e k _ _ ihl ihr cur =>
      let ev := encExpr shift e
      ihl (rset cur i (.atom (subN3Code ev (encInt k)))) &&
      ihr (rset cur i (.atom (subN3Code (encInt (Int.add k 1)) ev))))
    (fun i d k _ _ ihl ihr cur =>
      @EncDiv.casesOn (fun _ => Bool) (rgetC divs d) fun de dm =>
        ihl (rset cur i (.atom (subN3Code de (scaleN3 k dm)))) &&
        ihr (rset cur i (.atom (subN3Code (scaleN3 (Int.add k 1) dm) de))))
    p

noncomputable def validFast (shift : Nat) (t : RArray Formula) (ds : RArray DivSpec) (p : Proof) : Bool :=
  validEnc shift (Nat.shiftLeft 1 shift) (encDivTree shift ds) p (encTree shift t)

/-! Soundness proofs -/

def ncodeToCode (v : NCode) : Code :=
  ⟨if v.neg then -(v.mag : Int) else (v.mag : Int), (v.rad : Int)⟩

def n3ToCode (x : N3) : Code :=
  ⟨(x.p : Int) - (x.n : Int), (x.r : Int)⟩

def seenEnc (base : ℤ) (c : Context) : EncF → Prop
  | .atom v => Can base c (ncodeToCode v)
  | .alt l r => seenEnc base c l ∨ seenEnc base c r
  | .both l r => seenEnc base c l ∧ seenEnc base c r

def presentEnc (base : ℤ) (c : Context) : RArray EncF → Prop
  | .leaf v => seenEnc base c v
  | .branch _ a b => presentEnc base c a ∧ presentEnc base c b

def divHoldsEnc (base : ℤ) (c : Context) (ed : EncDiv) : Prop :=
  ∃ (fe fm : LinearForm),
    HasCode base (n3ToCode ed.e) fe ∧ HasCode base (n3ToCode ed.m) fm ∧
    0 < fm (point c) ∧ fm (point c) ∣ fe (point c)

def divsHoldEnc (base : ℤ) (c : Context) : RArray EncDiv → Prop
  | .leaf ed => divHoldsEnc base c ed
  | .branch _ a b => divsHoldEnc base c a ∧ divsHoldEnc base c b

theorem normN3_spec (p n r : Nat) : ncodeToCode (normN3 p n r) = ⟨(p : Int) - (n : Int), (r : Int)⟩ := by
  unfold normN3 ncodeToCode
  by_cases h : n ≤ p
  · have hb : Nat.ble n p = true := Nat.ble_eq.mpr h
    rw [hb]; simp; omega
  · have hb : Nat.ble n p = false := by
      cases hc : Nat.ble n p with
      | false => rfl
      | true => exact absurd (Nat.ble_eq.mp hc) h
    rw [hb]; simp; omega

theorem subN3Code_spec (a b : N3) :
    ncodeToCode (subN3Code a b) = diff (n3ToCode a) (n3ToCode b) := by
  cases a with
  | mk ap an ar =>
    cases b with
    | mk bp bn br =>
      change ncodeToCode (normN3 (Nat.add ap bn) (Nat.add an bp) (Nat.add ar br)) = _
      rw [normN3_spec]
      simp only [diff, n3ToCode, Nat.add_eq, Nat.cast_add]
      congr 1 <;> ring

theorem encInt_spec (k : Int) : n3ToCode (encInt k) = atom k := by
  cases k with
  | ofNat m => simp [encInt, n3ToCode, atom]
  | negSucc m =>
    simp only [encInt, n3ToCode, atom, Nat.cast_zero, zero_sub]
    rw [abs_of_neg (Int.negSucc_lt_zero m), Int.negSucc_eq]
    congr 1 <;> (push_cast; ring)

theorem scaleN3_spec (k : Int) (x : N3) : n3ToCode (scaleN3 k x) = mul k (n3ToCode x) := by
  cases x with
  | mk xp xn xr =>
    cases k with
    | ofNat m =>
      simp only [scaleN3, n3ToCode, mul, Nat.mul_eq, Nat.cast_mul, Int.ofNat_eq_coe,
        abs_of_nonneg (Int.natCast_nonneg m)]
      congr 1 <;> ring
    | negSucc m =>
      simp only [scaleN3, n3ToCode, mul, Nat.mul_eq, Nat.cast_mul]
      rw [abs_of_neg (Int.negSucc_lt_zero m), Int.negSucc_eq]
      congr 1 <;> (push_cast; ring)

theorem encExpr_num (shift : Nat) (k : Int) : encExpr shift (.num k) = encInt k := rfl
theorem encExpr_var (shift i : Nat) : encExpr shift (.var i) = ⟨Nat.shiftLeft 1 (Nat.mul shift (Nat.succ i)), 0, 1⟩ := rfl
theorem encExpr_add (shift : Nat) (a b : Expr) : encExpr shift (.add a b) =
    @N3.casesOn (fun _ => N3) (encExpr shift a) (fun ap an ar =>
      @N3.casesOn (fun _ => N3) (encExpr shift b) fun bp bn br =>
        ⟨Nat.add ap bp, Nat.add an bn, Nat.add ar br⟩) := rfl
theorem encExpr_sub (shift : Nat) (a b : Expr) : encExpr shift (.sub a b) =
    @N3.casesOn (fun _ => N3) (encExpr shift a) (fun ap an ar =>
      @N3.casesOn (fun _ => N3) (encExpr shift b) fun bp bn br =>
        ⟨Nat.add ap bn, Nat.add an bp, Nat.add ar br⟩) := rfl
theorem encExpr_neg (shift : Nat) (a : Expr) : encExpr shift (.neg a) =
    @N3.casesOn (fun _ => N3) (encExpr shift a) (fun ap an ar => ⟨an, ap, ar⟩) := rfl
theorem encExpr_mulL (shift : Nat) (k : Int) (a : Expr) : encExpr shift (.mulL k a) = scaleN3 k (encExpr shift a) := rfl
theorem encExpr_mulR (shift : Nat) (a : Expr) (k : Int) : encExpr shift (.mulR a k) = scaleN3 k (encExpr shift a) := rfl

theorem shiftLeft_one_eq_pow (k : Nat) : ((Nat.shiftLeft 1 k : Nat) : Int) = (2 : Int) ^ k := by
  change (((1 <<< k : Nat) : Int)) = (2 : Int) ^ k
  rw [Nat.shiftLeft_eq, one_mul, Nat.cast_pow]; rfl

theorem encExpr_spec (shift : Nat) : ∀ (e : Expr), n3ToCode (encExpr shift e) = encode ((2 : Int) ^ shift) e
  | .num k => encInt_spec k
  | .var i => by
    rw [encExpr_var]
    simp only [n3ToCode, encode, coeff, Nat.cast_zero, sub_zero]
    congr 1
    rw [shiftLeft_one_eq_pow, ← pow_mul]; rfl
  | .add a b => by
    have ha := encExpr_spec shift a; have hb := encExpr_spec shift b
    rw [encExpr_add]
    cases h1 : encExpr shift a; cases h2 : encExpr shift b
    rw [h1] at ha; rw [h2] at hb
    simp only [encode, inc, n3ToCode, Nat.add_eq, Nat.cast_add] at ha hb ⊢
    rw [← ha, ← hb]; congr 1 <;> ring
  | .sub a b => by
    have ha := encExpr_spec shift a; have hb := encExpr_spec shift b
    rw [encExpr_sub]
    cases h1 : encExpr shift a; cases h2 : encExpr shift b
    rw [h1] at ha; rw [h2] at hb
    simp only [encode, diff, n3ToCode, Nat.add_eq, Nat.cast_add] at ha hb ⊢
    rw [← ha, ← hb]; congr 1 <;> ring
  | .neg a => by
    have ha := encExpr_spec shift a
    rw [encExpr_neg]
    cases h1 : encExpr shift a; rw [h1] at ha
    simp only [encode, mul, n3ToCode, abs_neg, abs_one, one_mul, neg_one_mul] at ha ⊢
    rw [← ha]; congr 1 <;> ring
  | .mulL k a => by
    rw [encExpr_mulL, scaleN3_spec, encExpr_spec shift a]; rfl
  | .mulR a k => by
    rw [encExpr_mulR, scaleN3_spec, encExpr_spec shift a]; rfl

theorem encFormula_sound (shift : Nat) {c : Context} :
    ∀ {f : Formula}, seen c f → seenEnc ((2 : Int) ^ shift) c (encFormula shift f)
  | .le a b, h => by
    change Can ((2 : Int) ^ shift) c (ncodeToCode (subN3Code (encExpr shift a) (encExpr shift b)))
    rw [subN3Code_spec, encExpr_spec, encExpr_spec]
    refine ⟨_, diff_ok (encode_ok _ a) (encode_ok _ b), ?_⟩
    rw [denote_eq, denote_eq]; exact sub_nonpos.mpr h
  | .lt a b, h => by
    have ha := encExpr_spec shift a; have hb := encExpr_spec shift b
    show seenEnc ((2 : Int) ^ shift) c (@N3.casesOn (fun _ => EncF) (encExpr shift a) fun ap an ar =>
      @N3.casesOn (fun _ => EncF) (encExpr shift b) fun bp bn br =>
        .atom (normN3 (Nat.succ (Nat.add ap bn)) (Nat.add an bp) (Nat.succ (Nat.add ar br))))
    cases h1 : encExpr shift a with
    | mk ap an ar =>
      cases h2 : encExpr shift b with
      | mk bp bn br =>
        rw [h1] at ha; rw [h2] at hb
        change Can ((2 : Int) ^ shift) c (ncodeToCode (normN3 (Nat.succ (Nat.add ap bn)) (Nat.add an bp) (Nat.succ (Nat.add ar br))))
        rw [normN3_spec]
        have hd : HasCode ((2 : Int) ^ shift) (inc (diff (encode ((2 : Int) ^ shift) a) (encode ((2 : Int) ^ shift) b)) (atom 1))
            (fun x => (form a x - form b x) + 1 * x 0) :=
          inc_ok (diff_ok (encode_ok _ a) (encode_ok _ b)) (atom_ok _ 1)
        refine ⟨fun x => (form a x - form b x) + 1 * x 0, ?_, ?_⟩
        · convert hd using 1
          rw [← ha, ← hb]
          simp only [inc, diff, atom, n3ToCode, Nat.add_eq, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
          have h1' : |(1 : Int)| = 1 := by decide
          congr 1 <;> linarith [h1']
        · simp only [point, mul_one, denote_eq]
          have : a.denote c < b.denote c := h
          omega
  | .alt l r, h => h.imp (encFormula_sound shift) (encFormula_sound shift)
  | .both l r, h => ⟨encFormula_sound shift h.1, encFormula_sound shift h.2⟩

theorem encTree_present (shift : Nat) {c : Context} :
    ∀ {t : RArray Formula}, present c t → presentEnc ((2 : Int) ^ shift) c (encTree shift t)
  | .leaf f, h => encFormula_sound shift h
  | .branch _ a b, h => ⟨encTree_present shift h.1, encTree_present shift h.2⟩

theorem encDiv_sound (shift : Nat) {c : Context} {d : DivSpec} (h : divHolds c d) :
    divHoldsEnc ((2 : Int) ^ shift) c (encDiv shift d) := by
  refine ⟨form d.e, form d.m, ?_, ?_, ?_, ?_⟩
  · change HasCode ((2 : Int) ^ shift) (n3ToCode (encExpr shift d.e)) (form d.e)
    rw [encExpr_spec]; exact encode_ok _ d.e
  · change HasCode ((2 : Int) ^ shift) (n3ToCode (encExpr shift d.m)) (form d.m)
    rw [encExpr_spec]; exact encode_ok _ d.m
  · rw [denote_eq]; exact h.1
  · rw [denote_eq, denote_eq]; exact h.2

theorem encDivTree_sound (shift : Nat) {c : Context} :
    ∀ {ds : RArray DivSpec}, divsHold c ds → divsHoldEnc ((2 : Int) ^ shift) c (encDivTree shift ds)
  | .leaf d, h => encDiv_sound shift h
  | .branch _ a b, h => ⟨encDivTree_sound shift h.1, encDivTree_sound shift h.2⟩

theorem rget_present {base : ℤ} {c : Context} : ∀ {t : RArray EncF}, presentEnc base c t → ∀ i, seenEnc base c (rget t i)
  | .leaf _, h, _ => h
  | .branch _ _ _, h, i => by
    show seenEnc base c (@Bool.casesOn (fun _ => EncF) (Nat.blt i _) (rget _ i) (rget _ i))
    cases Nat.blt i _
    · exact rget_present h.2 i
    · exact rget_present h.1 i

theorem rgetC_eq {α : Type} (t : RArray α) (i : Nat) : rgetC t i = rget t i := by
  cases i <;> rfl

theorem rgetC_present {base : ℤ} {c : Context} {t : RArray EncF} (h : presentEnc base c t) (i : Nat) :
    seenEnc base c (rgetC t i) := by
  rw [rgetC_eq]; exact rget_present h i

theorem rget_divs {base : ℤ} {c : Context} : ∀ {ds : RArray EncDiv}, divsHoldEnc base c ds → ∀ i, divHoldsEnc base c (rget ds i)
  | .leaf _, h, _ => h
  | .branch _ _ _, h, i => by
    show divHoldsEnc base c (@Bool.casesOn (fun _ => EncDiv) (Nat.blt i _) (rget _ i) (rget _ i))
    cases Nat.blt i _
    · exact rget_divs h.2 i
    · exact rget_divs h.1 i

theorem rgetC_divs {base : ℤ} {c : Context} {ds : RArray EncDiv} (h : divsHoldEnc base c ds) (i : Nat) :
    divHoldsEnc base c (rgetC ds i) := by
  rw [rgetC_eq]; exact rget_divs h i

theorem rset_present {base : ℤ} {c : Context} : ∀ {t : RArray EncF}, presentEnc base c t →
    ∀ (i : Nat) {v : EncF}, seenEnc base c v → presentEnc base c (rset t i v)
  | .leaf _, _, _, _, hv => hv
  | .branch k a b, h, i, v, hv => by
    show presentEnc base c (@Bool.casesOn (fun _ => RArray EncF) (Nat.blt i k) (.branch k a (rset b i v)) (.branch k (rset a i v) b))
    cases Nat.blt i k
    · exact ⟨h.1, rset_present h.2 i hv⟩
    · exact ⟨rset_present h.1 i hv, h.2⟩

theorem pickEnc_sound {base : ℤ} {c : Context} {ef : EncF} (h : seenEnc base c ef) :
    seenEnc base c (pickEnc false ef) ∨ seenEnc base c (pickEnc true ef) := by
  cases ef with
  | atom _ => exact Or.inl h
  | alt _ _ => exact h
  | both _ _ => exact Or.inl h

theorem fstEnc_sound {base : ℤ} {c : Context} {ef : EncF} (h : seenEnc base c ef) : seenEnc base c (fstEnc ef) := by
  cases ef with
  | atom _ => exact zero_ok base c
  | alt _ _ => exact zero_ok base c
  | both _ _ => exact h.1

theorem sndEnc_sound {base : ℤ} {c : Context} {ef : EncF} (h : seenEnc base c ef) : seenEnc base c (sndEnc ef) := by
  cases ef with
  | atom _ => exact zero_ok base c
  | alt _ _ => exact zero_ok base c
  | both _ _ => exact h.2

theorem projAtom_sound {base : ℤ} {c : Context} {ef : EncF} (h : seenEnc base c ef) :
    Can base c (ncodeToCode (projAtom ef)) := by
  cases ef with
  | atom _ => exact h
  | alt _ _ => exact zero_ok base c
  | both _ _ => exact zero_ok base c

theorem cut_sound {base : ℤ} (c : Context) (ev : N3) (fe : LinearForm) (hfe : HasCode base (n3ToCode ev) fe) (k : Int) :
    Can base c (ncodeToCode (subN3Code ev (encInt k))) ∨
    Can base c (ncodeToCode (subN3Code (encInt (Int.add k 1)) ev)) := by
  rw [subN3Code_spec, subN3Code_spec, encInt_spec, encInt_spec]
  rcases le_or_gt (fe (point c)) k with h | h
  · left
    refine ⟨_, diff_ok hfe (atom_ok base k), ?_⟩
    simp only [point, mul_one]; omega
  · right
    refine ⟨_, diff_ok (atom_ok base (Int.add k 1)) hfe, ?_⟩
    simp only [point, mul_one]; change (k + 1) - fe (point c) ≤ 0; omega

theorem div_sound {base : ℤ} {c : Context} {ed : EncDiv} (hd : divHoldsEnc base c ed) (k : Int) :
    Can base c (ncodeToCode (subN3Code ed.e (scaleN3 k ed.m))) ∨
    Can base c (ncodeToCode (subN3Code (scaleN3 (Int.add k 1) ed.m) ed.e)) := by
  obtain ⟨fe, fm, hfe, hfm, hpos, q, hq⟩ := hd
  rw [subN3Code_spec, subN3Code_spec, scaleN3_spec, scaleN3_spec]
  rcases le_or_gt q k with hle | hgt
  · left
    refine ⟨_, diff_ok hfe (mul_ok k hfm), ?_⟩
    have hm : fm (point c) * q ≤ fm (point c) * k := mul_le_mul_of_nonneg_left hle hpos.le
    rw [hq]; linarith
  · right
    refine ⟨_, diff_ok (mul_ok (Int.add k 1) hfm) hfe, ?_⟩
    have hle' : Int.add k 1 ≤ q := by change k + 1 ≤ q; omega
    have hm : fm (point c) * Int.add k 1 ≤ fm (point c) * q := mul_le_mul_of_nonneg_left hle' hpos.le
    rw [hq]; linarith

theorem overNat_sound {baseN : Nat} {c : Context} {p neg r : Nat}
    (hb : 0 < (baseN : ℤ)) (hc : Can (baseN : ℤ) c ⟨(p : Int) - neg, r⟩)
    (ho : overNat baseN p neg r = true) : False := by
  unfold overNat at ho
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.add_eq] at ho
  apply excess hb hc
  · dsimp only; omega
  · dsimp only; omega

theorem combine_ncode {base : ℤ} {c : Context} {p neg r a : Nat} {v : NCode}
    (hc : Can base c ⟨(p : Int) - neg, r⟩) (hv : Can base c (ncodeToCode v)) :
    (v.neg = false → Can base c ⟨((Nat.add p (Nat.mul a v.mag) : Nat) : Int) - neg, (Nat.add r (Nat.mul a v.rad) : Nat)⟩) ∧
    (v.neg = true → Can base c ⟨(p : Int) - (Nat.add neg (Nat.mul a v.mag) : Nat), (Nat.add r (Nat.mul a v.rad) : Nat)⟩) := by
  have hcomb := combine a hv hc
  constructor
  · intro hf
    convert hcomb using 1
    simp only [inc, mul, ncodeToCode, hf, Bool.false_eq_true, ↓reduceIte, Nat.add_eq, Nat.mul_eq,
      Nat.cast_add, Nat.cast_mul, abs_of_nonneg (Int.natCast_nonneg a)]
    congr 1 <;> ring
  · intro ht
    convert hcomb using 1
    simp only [inc, mul, ncodeToCode, ht, ↓reduceIte, Nat.add_eq, Nat.mul_eq,
      Nat.cast_add, Nat.cast_mul, abs_of_nonneg (Int.natCast_nonneg a)]
    congr 1 <;> ring

theorem payLoop_succ (baseN : Nat) (cur : RArray EncF) (b mask n rem p neg r : Nat) :
    payLoop baseN cur b mask (n + 1) rem p neg r =
      let a := Nat.shiftRight (Nat.land rem mask) 8
      let idx := Nat.land rem 255
      @NCode.casesOn (fun _ => Bool) (projAtom (rgetC cur idx)) (fun vn vm vr =>
        @Bool.casesOn (fun _ => Bool) vn
          (payLoop baseN cur b mask n (Nat.shiftRight rem b) (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
          (payLoop baseN cur b mask n (Nat.shiftRight rem b) p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)))) := rfl

theorem payStep_sound {baseN : Nat} {c : Context} {cur : RArray EncF}
    (b mask n rem p neg r a : Nat) (ef : EncF)
    (hef : seenEnc (baseN : ℤ) c ef) (hc : Can (baseN : ℤ) c ⟨(p : Int) - neg, r⟩)
    (ih : ∀ (rem' p' neg' r' : Nat), Can (baseN : ℤ) c ⟨(p' : Int) - neg', r'⟩ →
      payLoop baseN cur b mask n rem' p' neg' r' = true → False)
    (h : (@NCode.casesOn (fun _ => Bool) (projAtom ef) fun vn vm vr =>
      @Bool.casesOn (fun _ => Bool) vn
        (payLoop baseN cur b mask n (Nat.shiftRight rem b) (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
        (payLoop baseN cur b mask n (Nat.shiftRight rem b) p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)))) = true) :
    False := by
  have hp := projAtom_sound hef
  have hcomb := @combine_ncode (baseN : ℤ) c p neg r a (projAtom ef) hc hp
  cases hv : projAtom ef with
  | mk vn vm vr =>
    rw [hv] at h hcomb
    cases vn with
    | false => exact ih _ _ _ _ (hcomb.1 rfl) h
    | true => exact ih _ _ _ _ (hcomb.2 rfl) h

theorem payLoop_sound {baseN : Nat} {c : Context} {cur : RArray EncF}
    (hb : 0 < (baseN : ℤ)) (h1 : presentEnc (baseN : ℤ) c cur) (b mask : Nat) :
    ∀ (n rem p neg r : Nat), Can (baseN : ℤ) c ⟨(p : Int) - neg, r⟩ →
      payLoop baseN cur b mask n rem p neg r = true → False
  | 0, _, p, neg, r, hc, h => overNat_sound hb hc h
  | n + 1, rem, p, neg, r, hc, h => by
    rw [payLoop_succ] at h
    exact payStep_sound b mask n rem p neg r
      (Nat.shiftRight (Nat.land rem mask) 8)
      (rgetC cur (Nat.land rem 255))
      (rgetC_present h1 _) hc (payLoop_sound hb h1 b mask n) h

theorem validEnc_sound (shift baseN : Nat) (heq : (baseN : ℤ) = (2 : Int) ^ shift)
    {c : Context} {divs : RArray EncDiv} (hd : divsHoldEnc (baseN : ℤ) c divs) :
    ∀ (p : Proof) (cur : RArray EncF), presentEnc (baseN : ℤ) c cur → validEnc shift baseN divs p cur = true → False
  | .sum b n k, cur, h1, h => by
    have hb : 0 < (baseN : ℤ) := by rw [heq]; positivity
    exact payLoop_sound hb h1 b (Nat.sub (Nat.shiftLeft 1 b) 1) n k 0 0 0 (zero_ok _ c) h
  | .step i l r, cur, h1, h => by
    change (validEnc shift baseN divs l (rset cur i (pickEnc false (rgetC cur i))) &&
      validEnc shift baseN divs r (rset cur i (pickEnc true (rgetC cur i)))) = true at h
    rw [Bool.and_eq_true] at h
    rcases pickEnc_sound (rgetC_present h1 i) with hl | hr
    · exact validEnc_sound shift baseN heq hd l _ (rset_present h1 i hl) h.1
    · exact validEnc_sound shift baseN heq hd r _ (rset_present h1 i hr) h.2
  | .unp i j p, cur, h1, h => by
    have hold := rgetC_present h1 i
    exact validEnc_sound shift baseN heq hd p _
      (rset_present (rset_present h1 i (fstEnc_sound hold)) j (sndEnc_sound hold)) h
  | .cutV i v k l r, cur, h1, h => by
    let ev : N3 := ⟨Nat.shiftLeft 1 (Nat.mul shift (Nat.succ v)), 0, 1⟩
    have hfe : HasCode (baseN : ℤ) (n3ToCode ev) (form (.var v)) := by
      rw [heq]
      change HasCode ((2 : Int) ^ shift) (n3ToCode (encExpr shift (.var v))) (form (.var v))
      rw [encExpr_spec]; exact encode_ok _ (.var v)
    change (validEnc shift baseN divs l (rset cur i (.atom (subN3Code ev (encInt k)))) &&
      validEnc shift baseN divs r (rset cur i (.atom (subN3Code (encInt (Int.add k 1)) ev)))) = true at h
    rw [Bool.and_eq_true] at h
    rcases cut_sound c ev (form (.var v)) hfe k with hl | hr
    · exact validEnc_sound shift baseN heq hd l _ (rset_present h1 i (v := .atom _) hl) h.1
    · exact validEnc_sound shift baseN heq hd r _ (rset_present h1 i (v := .atom _) hr) h.2
  | .cut i e k l r, cur, h1, h => by
    have hfe : HasCode (baseN : ℤ) (n3ToCode (encExpr shift e)) (form e) := by
      rw [heq, encExpr_spec]; exact encode_ok _ e
    change (validEnc shift baseN divs l (rset cur i (.atom (subN3Code (encExpr shift e) (encInt k)))) &&
      validEnc shift baseN divs r (rset cur i (.atom (subN3Code (encInt (Int.add k 1)) (encExpr shift e))))) = true at h
    rw [Bool.and_eq_true] at h
    rcases cut_sound c (encExpr shift e) (form e) hfe k with hl | hr
    · exact validEnc_sound shift baseN heq hd l _ (rset_present h1 i (v := .atom _) hl) h.1
    · exact validEnc_sound shift baseN heq hd r _ (rset_present h1 i (v := .atom _) hr) h.2
  | .div i d k l r, cur, h1, h => by
    have hdd := rgetC_divs hd d
    change (@EncDiv.casesOn (fun _ => Bool) (rgetC divs d) fun de dm =>
      validEnc shift baseN divs l (rset cur i (.atom (subN3Code de (scaleN3 k dm)))) &&
      validEnc shift baseN divs r (rset cur i (.atom (subN3Code (scaleN3 (Int.add k 1) dm) de)))) = true at h
    cases heqd : rgetC divs d with
    | mk de dm =>
      rw [heqd] at h hdd
      rw [Bool.and_eq_true] at h
      rcases div_sound hdd k with hl | hr
      · exact validEnc_sound shift baseN heq hd l _ (rset_present h1 i (v := .atom _) hl) h.1
      · exact validEnc_sound shift baseN heq hd r _ (rset_present h1 i (v := .atom _) hr) h.2

theorem sumFalse (shift : Nat) (c : Context) (t : RArray Formula) (ds : RArray DivSpec) (p : Proof)
    (h : present c t) (hd : divsHold c ds) (cert : validFast shift t ds p = true) : False := by
  have heq : ((Nat.shiftLeft 1 shift : Nat) : ℤ) = (2 : Int) ^ shift := shiftLeft_one_eq_pow shift
  have h1 : presentEnc ((Nat.shiftLeft 1 shift : Nat) : ℤ) c (encTree shift t) := by
    rw [heq]; exact encTree_present shift h
  have h2 : divsHoldEnc ((Nat.shiftLeft 1 shift : Nat) : ℤ) c (encDivTree shift ds) := by
    rw [heq]; exact encDivTree_sound shift hd
  exact validEnc_sound shift (Nat.shiftLeft 1 shift) heq h2 p (encTree shift t) h1 cert

inductive UProof where
  | vsum  : Nat → Nat → UProof
  | sum2  : Nat → Nat → UProof
  | stepU : Nat → UProof → UProof → UProof
  | unpU  : Nat → UProof → UProof
  | cutVU : Nat → Int → UProof → UProof → UProof
  | cutEU : Expr → Int → UProof → UProof → UProof
  | divU  : Nat → Int → UProof → UProof → UProof

noncomputable def insertUnp (ef : EncF) : RArray EncF → Nat → Nat → RArray EncF × Nat :=
  @EncF.rec (fun _ => RArray EncF → Nat → Nat → RArray EncF × Nat)
    (fun v cur slot nf => (rset cur slot (.atom v), nf))
    (fun l r _ _ cur slot nf => (rset cur slot (.alt l r), nf))
    (fun _ _ ihl ihr cur slot nf =>
      @Prod.casesOn (RArray EncF) Nat (fun _ => RArray EncF × Nat)
        (ihl cur slot (Nat.add nf 1)) fun cur1 nf1 =>
        ihr cur1 nf nf1)
    ef

noncomputable def check2 (baseN : Nat) (cur : RArray EncF) (i j : Nat) : Bool :=
  @NCode.casesOn (fun _ => Bool) (projAtom (rgetC cur i)) fun n1 m1 r1 =>
    @NCode.casesOn (fun _ => Bool) (projAtom (rgetC cur j)) fun n2 m2 r2 =>
      @Bool.casesOn (fun _ => Bool) n1
        (@Bool.casesOn (fun _ => Bool) n2
          (overNat baseN (Nat.add m1 m2) 0 (Nat.add r1 r2))
          (overNat baseN m1 m2 (Nat.add r1 r2)))
        (@Bool.casesOn (fun _ => Bool) n2
          (overNat baseN m2 m1 (Nat.add r1 r2))
          false)

noncomputable def payLoopV (baseN : Nat) (cur : RArray EncF) (n : Nat) :
    Nat → Nat → Nat → Nat → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Nat → Nat → Bool)
    (fun _ p neg r => overNat baseN p neg r)
    (fun _ ih rem p neg r =>
      let idx := Nat.land rem 127
      @Bool.casesOn (fun _ => Bool) (Nat.beq (Nat.land rem 128) 0)
        -- big weight: 4-bit nbytes at bits 8..11, weight at bits 12..12+8*nb-1
        (let nb := Nat.land (Nat.shiftRight rem 8) 63
         let sh := Nat.mul nb 8
         let r1 := Nat.shiftRight rem 14
         let a := Nat.land r1 (Nat.sub (Nat.shiftLeft 1 sh) 1)
         let rem' := Nat.shiftRight r1 sh
         @NCode.casesOn (fun _ => Bool) (projAtom (rgetC cur idx)) fun vn vm vr =>
           @Bool.casesOn (fun _ => Bool) vn
             (ih rem' (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
             (ih rem' p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))
        -- small weight: 8-bit weight at bits 8..15
        (let a := Nat.land (Nat.shiftRight rem 8) 255
         let rem' := Nat.shiftRight rem 16
         @NCode.casesOn (fun _ => Bool) (projAtom (rgetC cur idx)) fun vn vm vr =>
           @Bool.casesOn (fun _ => Bool) vn
             (ih rem' (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
             (ih rem' p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)))))
    n

noncomputable def validU (shift baseN : Nat) (divs : RArray EncDiv) (p : UProof) :
    RArray EncF → Nat → Bool :=
  @UProof.rec (fun _ => RArray EncF → Nat → Bool)
    (fun n k cur _ => payLoopV baseN cur n k 0 0 0)
    (fun i j cur _ => check2 baseN cur i j)
    (fun i _ _ ihl ihr cur nf =>
      let old := rgetC cur i
      (@Prod.casesOn (RArray EncF) Nat (fun _ => Bool)
        (insertUnp (pickEnc false old) cur i nf) fun cL nL => ihl cL nL) &&
      (@Prod.casesOn (RArray EncF) Nat (fun _ => Bool)
        (insertUnp (pickEnc true old) cur i nf) fun cR nR => ihr cR nR))
    (fun i _ ih cur nf =>
      let old := rgetC cur i
      @Prod.casesOn (RArray EncF) Nat (fun _ => Bool)
        (insertUnp old cur i nf) fun c1 n1 => ih c1 n1)
    (fun v k _ _ ihl ihr cur nf =>
      let ev : N3 := ⟨Nat.shiftLeft 1 (Nat.mul shift (Nat.succ v)), 0, 1⟩
      let nf1 := Nat.add nf 1
      ihl (rset cur nf (.atom (subN3Code ev (encInt k)))) nf1 &&
      ihr (rset cur nf (.atom (subN3Code (encInt (Int.add k 1)) ev))) nf1)
    (fun e k _ _ ihl ihr cur nf =>
      let ev := encExpr shift e
      let nf1 := Nat.add nf 1
      ihl (rset cur nf (.atom (subN3Code ev (encInt k)))) nf1 &&
      ihr (rset cur nf (.atom (subN3Code (encInt (Int.add k 1)) ev))) nf1)
    (fun d k _ _ ihl ihr cur nf =>
      let nf1 := Nat.add nf 1
      @EncDiv.casesOn (fun _ => Bool) (rgetC divs d) fun de dm =>
        ihl (rset cur nf (.atom (subN3Code de (scaleN3 k dm)))) nf1 &&
        ihr (rset cur nf (.atom (subN3Code (scaleN3 (Int.add k 1) dm) de))) nf1)
    p

theorem insertUnp_present {base : ℤ} {c : Context} :
    ∀ (ef : EncF) (cur : RArray EncF) (slot nf : Nat),
      presentEnc base c cur → seenEnc base c ef → presentEnc base c (insertUnp ef cur slot nf).1
  | .atom _, cur, slot, _, h1, h => rset_present h1 slot h
  | .alt _ _, cur, slot, _, h1, h => rset_present h1 slot h
  | .both a b, cur, slot, nf, h1, h => by
    change presentEnc base c
      (@Prod.casesOn (RArray EncF) Nat (fun _ => RArray EncF × Nat)
        (insertUnp a cur slot (Nat.add nf 1)) fun cur1 nf1 =>
        insertUnp b cur1 nf nf1).1
    have ha := insertUnp_present a cur slot (Nat.add nf 1) h1 h.1
    cases heq : insertUnp a cur slot (Nat.add nf 1) with
    | mk cur1 nf1 =>
      rw [heq] at ha
      exact insertUnp_present b cur1 nf nf1 ha h.2

theorem check2_sound {baseN : Nat} {c : Context} {cur : RArray EncF}
    (hb : 0 < (baseN : ℤ)) (h1 : presentEnc (baseN : ℤ) c cur) (i j : Nat)
    (h : check2 baseN cur i j = true) : False := by
  have hi := projAtom_sound (rgetC_present h1 i)
  have hj := projAtom_sound (rgetC_present h1 j)
  unfold check2 at h
  cases hvi : projAtom (rgetC cur i) with
  | mk n1 m1 r1 =>
    cases hvj : projAtom (rgetC cur j) with
    | mk n2 m2 r2 =>
      rw [hvi] at hi h
      rw [hvj] at hj h
      have hcomb := combine 1 hj (combine 1 hi (zero_ok (baseN : ℤ) c))
      cases n1 with
      | false =>
        cases n2 with
        | false =>
          have hc : Can (baseN : ℤ) c ⟨((Nat.add m1 m2 : Nat) : Int) - (0 : Nat), (Nat.add r1 r2 : Nat)⟩ := by
            convert hcomb using 1
            simp only [inc, mul, ncodeToCode, Bool.false_eq_true, ↓reduceIte, Nat.add_eq,
              Nat.cast_add, Nat.cast_zero, abs_of_nonneg (Int.natCast_nonneg 1)]
            congr 1 <;> ring
          exact overNat_sound hb hc h
        | true =>
          have hc : Can (baseN : ℤ) c ⟨(m1 : Int) - (m2 : Nat), (Nat.add r1 r2 : Nat)⟩ := by
            convert hcomb using 1
            simp only [inc, mul, ncodeToCode, Bool.false_eq_true, ↓reduceIte, Nat.add_eq,
              Nat.cast_add, abs_of_nonneg (Int.natCast_nonneg 1)]
            congr 1 <;> ring
          exact overNat_sound hb hc h
      | true =>
        cases n2 with
        | false =>
          have hc : Can (baseN : ℤ) c ⟨(m2 : Int) - (m1 : Nat), (Nat.add r1 r2 : Nat)⟩ := by
            convert hcomb using 1
            simp only [inc, mul, ncodeToCode, Bool.false_eq_true, ↓reduceIte, Nat.add_eq,
              Nat.cast_add, abs_of_nonneg (Int.natCast_nonneg 1)]
            congr 1 <;> ring
          exact overNat_sound hb hc h
        | true => cases h

theorem payStepV_sound {baseN : Nat} {c : Context} {cur : RArray EncF}
    (n rem' p neg r a : Nat) (ef : EncF)
    (hef : seenEnc (baseN : ℤ) c ef) (hc : Can (baseN : ℤ) c ⟨(p : Int) - neg, r⟩)
    (ih : ∀ (rem0 p0 neg0 r0 : Nat), Can (baseN : ℤ) c ⟨(p0 : Int) - neg0, r0⟩ →
      payLoopV baseN cur n rem0 p0 neg0 r0 = true → False)
    (h : (@NCode.casesOn (fun _ => Bool) (projAtom ef) fun vn vm vr =>
      @Bool.casesOn (fun _ => Bool) vn
        (payLoopV baseN cur n rem' (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
        (payLoopV baseN cur n rem' p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)))) = true) :
    False := by
  have hp := projAtom_sound hef
  have hcomb := @combine_ncode (baseN : ℤ) c p neg r a (projAtom ef) hc hp
  cases hv : projAtom ef with
  | mk vn vm vr =>
    rw [hv] at h hcomb
    cases vn with
    | false => exact ih _ _ _ _ (hcomb.1 rfl) h
    | true => exact ih _ _ _ _ (hcomb.2 rfl) h

theorem payLoopV_succ (baseN : Nat) (cur : RArray EncF) (n rem p neg r : Nat) :
    payLoopV baseN cur (n + 1) rem p neg r =
      let idx := Nat.land rem 127
      @Bool.casesOn (fun _ => Bool) (Nat.beq (Nat.land rem 128) 0)
        (let nb := Nat.land (Nat.shiftRight rem 8) 63
         let sh := Nat.mul nb 8
         let r1 := Nat.shiftRight rem 14
         let a := Nat.land r1 (Nat.sub (Nat.shiftLeft 1 sh) 1)
         let rem' := Nat.shiftRight r1 sh
         @NCode.casesOn (fun _ => Bool) (projAtom (rgetC cur idx)) fun vn vm vr =>
           @Bool.casesOn (fun _ => Bool) vn
             (payLoopV baseN cur n rem' (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
             (payLoopV baseN cur n rem' p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr))))
        (let a := Nat.land (Nat.shiftRight rem 8) 255
         let rem' := Nat.shiftRight rem 16
         @NCode.casesOn (fun _ => Bool) (projAtom (rgetC cur idx)) fun vn vm vr =>
           @Bool.casesOn (fun _ => Bool) vn
             (payLoopV baseN cur n rem' (Nat.add p (Nat.mul a vm)) neg (Nat.add r (Nat.mul a vr)))
             (payLoopV baseN cur n rem' p (Nat.add neg (Nat.mul a vm)) (Nat.add r (Nat.mul a vr)))) := rfl

theorem payLoopV_sound {baseN : Nat} {c : Context} {cur : RArray EncF}
    (hb : 0 < (baseN : ℤ)) (h1 : presentEnc (baseN : ℤ) c cur) :
    ∀ (n rem p neg r : Nat), Can (baseN : ℤ) c ⟨(p : Int) - neg, r⟩ →
      payLoopV baseN cur n rem p neg r = true → False
  | 0, _, p, neg, r, hc, h => overNat_sound hb hc h
  | n + 1, rem, p, neg, r, hc, h => by
    rw [payLoopV_succ] at h
    cases hflg : Nat.beq (Nat.land rem 128) 0 with
    | false =>
      rw [hflg] at h
      exact payStepV_sound n _ p neg r _ (rgetC cur (Nat.land rem 127))
        (rgetC_present h1 _) hc (payLoopV_sound hb h1 n) h
    | true =>
      rw [hflg] at h
      exact payStepV_sound n _ p neg r _ (rgetC cur (Nat.land rem 127))
        (rgetC_present h1 _) hc (payLoopV_sound hb h1 n) h

theorem validU_sound (shift baseN : Nat) (heq : (baseN : ℤ) = (2 : Int) ^ shift)
    {c : Context} {divs : RArray EncDiv} (hd : divsHoldEnc (baseN : ℤ) c divs) :
    ∀ (p : UProof) (cur : RArray EncF) (nf : Nat),
      presentEnc (baseN : ℤ) c cur → validU shift baseN divs p cur nf = true → False
  | .vsum n k, cur, _, h1, h => by
    have hb : 0 < (baseN : ℤ) := by rw [heq]; positivity
    exact payLoopV_sound hb h1 n k 0 0 0 (zero_ok _ c) h
  | .sum2 i j, cur, _, h1, h => by
    have hb : 0 < (baseN : ℤ) := by rw [heq]; positivity
    exact check2_sound hb h1 i j h
  | .stepU i l r, cur, nf, h1, h => by
    change ((@Prod.casesOn (RArray EncF) Nat (fun _ => Bool)
        (insertUnp (pickEnc false (rgetC cur i)) cur i nf) fun cL nL => validU shift baseN divs l cL nL) &&
      (@Prod.casesOn (RArray EncF) Nat (fun _ => Bool)
        (insertUnp (pickEnc true (rgetC cur i)) cur i nf) fun cR nR => validU shift baseN divs r cR nR)) = true at h
    rw [Bool.and_eq_true] at h
    rcases pickEnc_sound (rgetC_present h1 i) with hl | hr
    · have hp := insertUnp_present (pickEnc false (rgetC cur i)) cur i nf h1 hl
      cases hq : insertUnp (pickEnc false (rgetC cur i)) cur i nf with
      | mk cL nL =>
        rw [hq] at hp h
        exact validU_sound shift baseN heq hd l cL nL hp h.1
    · have hp := insertUnp_present (pickEnc true (rgetC cur i)) cur i nf h1 hr
      cases hq : insertUnp (pickEnc true (rgetC cur i)) cur i nf with
      | mk cR nR =>
        rw [hq] at hp h
        exact validU_sound shift baseN heq hd r cR nR hp h.2
  | .unpU i p, cur, nf, h1, h => by
    change (@Prod.casesOn (RArray EncF) Nat (fun _ => Bool)
        (insertUnp (rgetC cur i) cur i nf) fun c1 n1 => validU shift baseN divs p c1 n1) = true at h
    have hp := insertUnp_present (rgetC cur i) cur i nf h1 (rgetC_present h1 i)
    cases hq : insertUnp (rgetC cur i) cur i nf with
    | mk c1 n1 =>
      rw [hq] at hp h
      exact validU_sound shift baseN heq hd p c1 n1 hp h
  | .cutVU v k l r, cur, nf, h1, h => by
    let ev : N3 := ⟨Nat.shiftLeft 1 (Nat.mul shift (Nat.succ v)), 0, 1⟩
    have hfe : HasCode (baseN : ℤ) (n3ToCode ev) (form (.var v)) := by
      rw [heq]
      change HasCode ((2 : Int) ^ shift) (n3ToCode (encExpr shift (.var v))) (form (.var v))
      rw [encExpr_spec]; exact encode_ok _ (.var v)
    change (validU shift baseN divs l (rset cur nf (.atom (subN3Code ev (encInt k)))) (Nat.add nf 1) &&
      validU shift baseN divs r (rset cur nf (.atom (subN3Code (encInt (Int.add k 1)) ev))) (Nat.add nf 1)) = true at h
    rw [Bool.and_eq_true] at h
    rcases cut_sound c ev (form (.var v)) hfe k with hl | hr
    · exact validU_sound shift baseN heq hd l _ _ (rset_present h1 nf (v := .atom _) hl) h.1
    · exact validU_sound shift baseN heq hd r _ _ (rset_present h1 nf (v := .atom _) hr) h.2
  | .cutEU e k l r, cur, nf, h1, h => by
    have hfe : HasCode (baseN : ℤ) (n3ToCode (encExpr shift e)) (form e) := by
      rw [heq, encExpr_spec]; exact encode_ok _ e
    change (validU shift baseN divs l (rset cur nf (.atom (subN3Code (encExpr shift e) (encInt k)))) (Nat.add nf 1) &&
      validU shift baseN divs r (rset cur nf (.atom (subN3Code (encInt (Int.add k 1)) (encExpr shift e)))) (Nat.add nf 1)) = true at h
    rw [Bool.and_eq_true] at h
    rcases cut_sound c (encExpr shift e) (form e) hfe k with hl | hr
    · exact validU_sound shift baseN heq hd l _ _ (rset_present h1 nf (v := .atom _) hl) h.1
    · exact validU_sound shift baseN heq hd r _ _ (rset_present h1 nf (v := .atom _) hr) h.2
  | .divU d k l r, cur, nf, h1, h => by
    have hdd := rgetC_divs hd d
    change (@EncDiv.casesOn (fun _ => Bool) (rgetC divs d) fun de dm =>
      validU shift baseN divs l (rset cur nf (.atom (subN3Code de (scaleN3 k dm)))) (Nat.add nf 1) &&
      validU shift baseN divs r (rset cur nf (.atom (subN3Code (scaleN3 (Int.add k 1) dm) de))) (Nat.add nf 1)) = true at h
    cases heqd : rgetC divs d with
    | mk de dm =>
      rw [heqd] at h hdd
      rw [Bool.and_eq_true] at h
      rcases div_sound hdd k with hl | hr
      · exact validU_sound shift baseN heq hd l _ _ (rset_present h1 nf (v := .atom _) hl) h.1
      · exact validU_sound shift baseN heq hd r _ _ (rset_present h1 nf (v := .atom _) hr) h.2

theorem sumFalseU (shift : Nat) (c : Context) (t : RArray Formula) (ds : RArray DivSpec)
    (p : UProof) (nf : Nat) (h : present c t) (hd : divsHold c ds)
    (cert : validU shift (Nat.shiftLeft 1 shift) (encDivTree shift ds) p (encTree shift t) nf = true) : False := by
  have heq : ((Nat.shiftLeft 1 shift : Nat) : ℤ) = (2 : Int) ^ shift := shiftLeft_one_eq_pow shift
  exact validU_sound shift (Nat.shiftLeft 1 shift) heq (by rw [heq]; exact encDivTree_sound shift hd) p
    (encTree shift t) nf (by rw [heq]; exact encTree_present shift h) cert

theorem sumFalseU0 (shift : Nat) (c : Context) (t : RArray Formula)
    (p : UProof) (nf : Nat) (h : present c t)
    (cert : validU shift (Nat.shiftLeft 1 shift) (encDivTree shift (.leaf ⟨.num 0, .num 1⟩)) p (encTree shift t) nf = true) : False :=
  sumFalseU shift c t (.leaf ⟨.num 0, .num 1⟩) p nf h ⟨Int.zero_lt_one, Int.one_dvd _⟩ cert

end ProximityPrize.SubmissionBinaryLower.LossECutSum

namespace ProximityPrize.SubmissionBinaryLower.LossECutSum.F
open ProximityPrize.SubmissionBinaryLower.LossECutSum
open Int.Internal.Linear
open Lean (RArray)
noncomputable section
abbrev _L {α : Type} := @RArray.leaf α
abbrev _B {α : Type} := @RArray.branch α
abbrev _n := Expr.num
abbrev _v := Expr.var
abbrev _a := Expr.add
abbrev _s := Expr.sub
abbrev _m := Expr.mulL
abbrev _r := Expr.mulR
abbrev _g := Expr.neg
abbrev _le := Formula.le
abbrev _lt := Formula.lt
abbrev _p (e : Expr) : Formula := .le (.num 0) e
abbrev _al := Formula.alt
abbrev _bo := Formula.both
abbrev _V := UProof.vsum
abbrev _Z := UProof.sum2
abbrev _J := UProof.stepU
abbrev _U := UProof.unpU
abbrev _C := UProof.cutVU
abbrev _E := UProof.cutEU
abbrev _go := LossECutSum.sumFalseU0
end
end ProximityPrize.SubmissionBinaryLower.LossECutSum.F
namespace ProximityPrize.SubmissionBinaryLower
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ubQ
open ProximityPrize.SubmissionBinaryLower.LossECutSum.F
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
def TerminalSiteKind.u4o:TerminalSiteKind→ℤ
 | .three=> -13
 | .one=> 28
 | .zero=> 30
 | _=> 0
private theorem uCVx
  (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb:ℤ)
  (ha:0≤a) (hh:0≤h) (ho:0≤o) (hg:0≤g) (hg1_0:0≤g1)
  (hyd:0≤yd) (hzd:0≤zd) (hP:0≤P) (hwp:0≤wp) (hm:0≤m) (hmcap:m≤2*th)
  (hyy:yy=0∨yy=1) (hff:a+h=2*o+yy) (hsf:o=2*e2+zz) (hwr:th=o+2*g)
  (hep:2*ep-m=0∨2*ep-m=1) (hdl:2*ep≤k)
  (hsc:(2*m≤th∧loss≤0)∨(th≤2*m∧loss≤2*m-th))
  (hpe:(ep≤th-m∧ep≤a+2*R)∨th-m-a=2*R)
  (hmp:g-R-pb≤P)
  (hpb:(th-ep-h≤0∧pb=0)∨(0≤th-ep-h∧2*pb-(th-ep-h)=0)∨(0≤th-ep-h∧2*pb-(th-ep-h)=1))
  (hcf:P=e2+2*wp)
  (hcr:(wp=g+zd∧g+zd≤g1+yd)∨(wp=g1+yd∧g1+yd≤g+zd)∨(g+zd=g1+yd∧g+zd≤wp))
  (hpeq:fw=wp+(R-g1)) (hdeq:k=2*kr)
  (hloss:loss = -(o+2*fw)) (hDeq:x=e2+wp) (hVeq:Vv=kr-2*x)
  (hSeq:sc=k+R-g1)
  (chg H az:ℤ) (hH:16≤H) (hchg:0≤chg) (hchgLo:g1-H≤chg)
  (hratio:4*az=zd+4*x+3*Vv-sc-zz)
  (hg1c:(g1=0∧zz=0)∨(g1=0∧zz=1)∨(g1=H∧zd=0∧zz=0)∨(2*H≤g1∧zd=0∧zz=0))
  (hrg:16*az≤5*H∨6*H≤16*az):
  11*(g1-R)≤3*k+30*x+6*zz+3*chg+(0):=by
 suffices hgoal:11*(g1-R)-(3*k+30*x+6*zz+3*chg)≤0 by linarith only[hgoal]
 have hyy0:0≤yy:=by rcases hyy with h | h<;>omega
 have hyy1:yy≤1:=by rcases hyy with h | h<;>omega
 have hep0:0≤2*ep-m:=by rcases hep with h | h<;>omega
 have hep1:2*ep-m≤1:=by rcases hep with h | h<;>omega
 by_contra! _bad
 let _l0 := _V 13 _h0
 let _l1 := _V 4 0x23801350125011c
 let _l2 := _V 14 0x133806370b31012e08270b1b03190b150b140310030f030a0b081e01
 let _l3 := _V 16 _h1
 let _l4 := _V 16 _h2
 let _l5 := _V 16 0x203802371631042e1628202716252c1b171916162c1517100c0f0c0a2c087801
 let _l6 := _V 16 0x2c380f371631022e0329102703260324161b16151c140610060f060a16083c01
 let _l7 := _V 21 _h3
 let _l8 := _V 19 0x133546311630142f062e02283725281f211c461b14181a1542141210120f120a46081607b401
 let _l9 := _V 18 _h4
 let _l10 := _V 18 _h5
 let _l11 := _V 17 (_x0 _h1 208 0x1237340100020007)
 let _l12 := _V 17 (_x0 _h2 224 0x123634020007)
 let _l13 := _V 17 0x6e381b372c31082e1528402715251724581b2c1658152e142e10180f180a5808f001
 let _l14 := _V 16 0x2436162f042e4c273c252c1f161e261c011916180c1517100c0f0c0b0c027801
 let _l15 := _V 15 (_x0 _h0 66 0x98e004dcd0180000000000285400000054143404b43)
 let _l16 := _V 15 _h6
 let _l17 := _V 15 0x74380437212f062e012972272025421f201e211802142210120f120ab401
 let _l18 := _V 14 _h7
 let _l19 := _V 13 (_x0 _h0 193 0x1)
 let _l20 := _V 13 (_x0 _h0 96 0x340d0a180901240938021d3a0503)
 let _l21 := _V 22 0x168d8b8d404b02b4fe332030172f0a2e202c012c0aa85ca65894b87d58705c608058042829520122e101e0f1e0b01f60a0804b0281
 let _l22 := _V 22 _h8
 let _l23 := _V 20 0x58381b37263426332631032f042e262a062903260324061f261b031832140c100c0f0c0a26087801
 let _l24 := _V 19 0x663827373c311030082e102b292809252324781b2c165815261410133610180f180a7808f001
 let _l25 := _V 19 _h9
 let _l26 := _V 19 (_x0 _h9 272 0x1)
 let _l27 := _V 18 (_x0 _h4 240 0x7)
 let _l28 := _V 18 (_x0 _h5 256 0x7)
 let _l29 := _V 18 0x24374c364c34162f042e4c2a3c252c1f151e011d261c1618011617100c0f0c0a4c027801
 let _l30 := _V 18 0x24364c34162f042e4c2a3c252c1f151e011d261c16180116581517100c0f0c0ba4027801
 let _l31 := _V 18 0x48379836983498332c2f082e982a7825581f2a1e4c1c011a2c182d10180f180a9802f001
 let _l32 := _V 17 0x24364c34162f042e4c2d26283c252c1f131a1f1916180c150c100c0f0c0b0c027801
 let _l33 := _V 15 (_x0 _h0 66 0x98e004dcd0040000000000285400000054143404b43)
 exact _go 24 (_B 13 (_B 6 (_B 3 (_B 1 (_L H) (_B 2 (_L P) (_L R))) (_B 4 (_L Vv) (_B 5 (_L a) (_L az)))) (_B 9 (_B 7 (_L chg) (_B 8 (_L e2) (_L ep))) (_B 11 (_B 10 (_L fw) (_L g)) (_B 12 (_L g1) (_L h))))) (_B 20 (_B 16 (_B 14 (_L k) (_B 15 (_L kr) (_L loss))) (_B 18 (_B 17 (_L m) (_L o)) (_B 19 (_L pb) (_L sc)))) (_B 23 (_B 21 (_L th) (_B 22 (_L wp) (_L x))) (_B 25 (_B 24 (_L yd) (_L yy)) (_B 26 (_L zd) (_L zz))))))
   (_B 29 (_B 14 (_B 7 (_B 3 (_B 1 (_L (_le (_v 22) (_a (_v 7) (_v 21)))) (_B 2 (_L (_le (_a (_v 7) (_v 21)) (_v 22))) (_L (_le (_n 16) (_v 0))))) (_B 5 (_B 4 (_L (_le (_v 19) (_s (_a (_v 13) (_v 2)) (_v 11)))) (_L (_le (_s (_a (_v 13) (_v 2)) (_v 11)) (_v 19)))) (_B 6 (_L (_le (_v 3) (_s (_v 14) (_m 2 (_v 22))))) (_L (_le (_s (_v 14) (_m 2 (_v 22))) (_v 3)))))) (_B 10 (_B 8 (_L (_p (_v 4))) (_B 9 (_L (_le (_v 1) (_a (_v 7) (_m 2 (_v 21))))) (_L (_le (_a (_v 7) (_m 2 (_v 21))) (_v 1))))) (_B 12 (_B 11 (_L (_p (_v 6))) (_L (_le (_s (_v 11) (_v 0)) (_v 6)))) (_B 13 (_L (_al (_bo (_bo (_le (_v 21) (_a (_v 10) (_v 25))) (_le (_a (_v 10) (_v 25)) (_v 21))) (_le (_a (_v 10) (_v 25)) (_a (_v 11) (_v 23)))) (_al (_bo (_bo (_le (_v 21) (_a (_v 11) (_v 23))) (_le (_a (_v 11) (_v 23)) (_v 21))) (_le (_a (_v 11) (_v 23)) (_a (_v 10) (_v 25)))) (_bo (_bo (_le (_a (_v 10) (_v 25)) (_a (_v 11) (_v 23))) (_le (_a (_v 11) (_v 23)) (_a (_v 10) (_v 25)))) (_le (_a (_v 10) (_v 25)) (_v 21)))))) (_L (_le (_v 13) (_m 2 (_v 14)))))))) (_B 21 (_B 17 (_B 15 (_L (_le (_m 2 (_v 14)) (_v 13))) (_B 16 (_L (_le (_m 2 (_v 8)) (_v 13))) (_L (_p (_s (_m 2 (_v 8)) (_v 16)))))) (_B 19 (_B 18 (_L (_le (_s (_m 2 (_v 8)) (_v 16)) (_n 1))) (_L (_le (_a (_v 4) (_v 12)) (_a (_m 2 (_v 17)) (_v 24))))) (_B 20 (_L (_le (_a (_m 2 (_v 17)) (_v 24)) (_a (_v 4) (_v 12)))) (_L (_p (_v 10)))))) (_B 25 (_B 23 (_B 22 (_L (_al (_bo (_bo (_le (_v 11) (_n 0)) (_le (_n 0) (_v 11))) (_bo (_le (_v 26) (_n 0)) (_le (_n 0) (_v 26)))) (_al (_bo (_bo (_le (_v 11) (_n 0)) (_le (_n 0) (_v 11))) (_bo (_le (_v 26) (_n 1)) (_le (_n 1) (_v 26)))) (_al (_bo (_bo (_le (_v 11) (_v 0)) (_le (_v 0) (_v 11))) (_bo (_bo (_le (_v 25) (_n 0)) (_le (_n 0) (_v 25))) (_bo (_le (_v 26) (_n 0)) (_le (_n 0) (_v 26))))) (_bo (_le (_m 2 (_v 0)) (_v 11)) (_bo (_bo (_le (_v 25) (_n 0)) (_le (_n 0) (_v 25))) (_bo (_le (_v 26) (_n 0)) (_le (_n 0) (_v 26))))))))) (_L (_p (_v 12)))) (_B 24 (_L (_le (_v 15) (_g (_a (_v 17) (_m 2 (_v 9)))))) (_L (_le (_g (_a (_v 17) (_m 2 (_v 9)))) (_v 15))))) (_B 27 (_B 26 (_L (_p (_v 16))) (_L (_le (_v 16) (_m 2 (_v 20))))) (_B 28 (_L (_le (_s (_s (_v 10) (_v 2)) (_v 18)) (_v 1))) (_L (_p (_v 17)))))))) (_B 44 (_B 36 (_B 32 (_B 30 (_L (_al (_bo (_le (_s (_s (_v 20) (_v 8)) (_v 12)) (_n 0)) (_bo (_le (_v 18) (_n 0)) (_le (_n 0) (_v 18)))) (_al (_bo (_p (_s (_s (_v 20) (_v 8)) (_v 12))) (_bo (_le (_s (_m 2 (_v 18)) (_s (_s (_v 20) (_v 8)) (_v 12))) (_n 0)) (_le (_n 0) (_s (_m 2 (_v 18)) (_s (_s (_v 20) (_v 8)) (_v 12)))))) (_bo (_p (_s (_s (_v 20) (_v 8)) (_v 12))) (_bo (_le (_s (_m 2 (_v 18)) (_s (_s (_v 20) (_v 8)) (_v 12))) (_n 1)) (_le (_n 1) (_s (_m 2 (_v 18)) (_s (_s (_v 20) (_v 8)) (_v 12))))))))) (_B 31 (_L (_al (_bo (_le (_v 8) (_s (_v 20) (_v 16))) (_le (_v 8) (_a (_v 4) (_m 2 (_v 2))))) (_bo (_le (_s (_s (_v 20) (_v 16)) (_v 4)) (_m 2 (_v 2))) (_le (_m 2 (_v 2)) (_s (_s (_v 20) (_v 16)) (_v 4)))))) (_L (_le (_v 9) (_a (_v 21) (_s (_v 2) (_v 11))))))) (_B 34 (_B 33 (_L (_le (_a (_v 21) (_s (_v 2) (_v 11))) (_v 9))) (_L (_le (_m 4 (_v 5)) (_s (_s (_a (_a (_v 25) (_m 4 (_v 22))) (_m 3 (_v 3))) (_v 19)) (_v 26))))) (_B 35 (_L (_le (_s (_s (_a (_a (_v 25) (_m 4 (_v 22))) (_m 3 (_v 3))) (_v 19)) (_v 26)) (_m 4 (_v 5)))) (_L (_al (_le (_m 16 (_v 5)) (_m 5 (_v 0))) (_le (_m 6 (_v 0)) (_m 16 (_v 5)))))))) (_B 40 (_B 38 (_B 37 (_L (_al (_bo (_le (_m 2 (_v 16)) (_v 20)) (_le (_v 15) (_n 0))) (_bo (_le (_v 20) (_m 2 (_v 16))) (_le (_v 15) (_s (_m 2 (_v 16)) (_v 20)))))) (_L (_le (_v 17) (_a (_m 2 (_v 7)) (_v 26))))) (_B 39 (_L (_le (_a (_m 2 (_v 7)) (_v 26)) (_v 17))) (_L (_p (_v 21))))) (_B 42 (_B 41 (_L (_le (_v 20) (_a (_v 17) (_m 2 (_v 10))))) (_L (_le (_a (_v 17) (_m 2 (_v 10))) (_v 20)))) (_B 43 (_L (_p (_v 23))) (_L (_p (_v 24))))))) (_B 51 (_B 47 (_B 45 (_L (_le (_v 24) (_n 1))) (_B 46 (_L (_p (_v 25))) (_L (_lt (_n 0) (_s (_m 11 (_s (_v 11) (_v 2))) (_a (_a (_a (_m 3 (_v 13)) (_m 30 (_v 22))) (_m 6 (_v 26))) (_m 3 (_v 6)))))))) (_B 49 (_B 48 (_L (_p (_n 0))) (_L (_p (_n 0)))) (_B 50 (_L (_p (_n 0))) (_L (_p (_n 0)))))) (_B 55 (_B 53 (_B 52 (_L (_p (_n 0))) (_L (_p (_n 0)))) (_B 54 (_L (_p (_n 0))) (_L (_p (_n 0))))) (_B 57 (_B 56 (_L (_p (_n 0))) (_L (_p (_n 0)))) (_B 58 (_L (_p (_n 0))) (_L (_p (_n 0)))))))))
   (_J 36 (_J 30 (_J 29 (_J 12 (_J 21 _l0 (_J 21 (_C 7 (-1) _l1 _l2) (_J 21 _l19 (_V 17 0x24364c34162f042e4c2d26283c252c1f261e451916180c151f100c0f0c0b0c027801)))) (_J 12 (_J 21 _l0 (_J 21 (_C 7 (-1) _l1 _l2) (_J 21 _l3 _l4))) (_J 21 _l0 (_J 21 (_C 7 (-1) _l1 _l2) (_J 21 _l11 _l12))))) (_J 29 (_J 12 (_J 21 _l0 (_J 21 (_C 7 (-1) _l1 _l20) (_J 21 _l19 _l32))) (_J 12 (_J 21 (_V 19 0x22354c342631062f082e4c2a262852250c1f261c4c1b2b19061826162b10180f180a4c08f001) (_J 21 (_C 7 (-1) _l1 _l5) (_J 21 _l3 _l4))) (_J 21 _l0 (_J 21 (_C 7 (-1) _l1 _l15) (_J 21 _l11 _l12))))) (_J 12 (_J 21 _l0 (_J 21 (_C 7 (-1) _l1 _l33) (_J 21 _l19 _l32))) (_J 12 (_J 21 _l0 (_J 21 (_C 7 (-1) _l1 _l20) (_J 21 _l3 _l4))) (_J 21 _l0 (_J 21 (_C 7 (-1) _l1 _l15) (_J 21 _l11 _l12))))))) (_J 29 (_J 12 (_J 21 _l0 (_J 21 (_C 7 (-1) _l1 _l2) (_J 21 _l9 _l10))) (_J 12 (_J 21 _l0 (_J 21 (_C 7 (-1) _l1 _l2) (_J 21 (_V 20 _ha) (_V 20 _hb)))) (_J 21 _l0 (_J 21 (_C 7 (-1) _l1 _l2) (_J 21 (_V 21 (_x0 _ha 286 0x6c3788017c020007)) (_V 21 (_x0 _hb 330 0x6c36f4020007))))))) (_J 29 (_J 12 (_J 21 (_V 16 (_x0 _h6 59 0x486ad002000000000014341a207472024e00720a00004e001)) (_J 21 (_C 7 (-1) _l1 _l5) (_J 21 _l9 _l10))) (_J 12 (_J 21 _l0 (_J 21 (_C 7 (-1) _l1 _l5) (_J 21 _l3 _l4))) (_J 21 (_V 16 (_x0 _h6 59 0x486ad00c000000000014341a207472024e00720a00004e001)) (_J 21 (_C 7 (-1) _l1 _l5) (_J 21 _l27 _l28))))) (_J 12 (_J 21 _l0 (_J 21 (_C 7 (-1) _l1 _l33) (_J 21 _l9 _l10))) (_J 12 (_J 21 _l0 (_J 21 (_C 7 (-1) _l1 _l20) (_J 21 _l3 _l4))) (_J 21 _l0 (_J 21 (_C 7 (-1) _l1 _l15) (_J 21 _l27 _l28)))))))) (_J 30 (_J 29 (_J 12 (_J 21 _l18 (_J 21 (_C 7 (-1) _l1 _l6) (_J 21 (_V 14 _hc) _l14))) (_J 12 (_J 21 (_V 19 0x22354c344c31062f082e4c2a52250c1f4c1c4c1b031a0f1906184c141810180f180a4c08f001) (_J 21 (_C 7 (-1) _l1 _l6) (_J 21 (_V 17 0x24374c364c34162f042e4c2a3c252c1f161e261c0119161817100c0f0c0a4c027801) (_V 17 0x24364c34162f042e4c2a3c252c1f161e261c01191618581517100c0f0c0ba4027801)))) (_J 21 _l18 (_J 21 (_C 7 (-1) _l1 _l23) (_J 21 (_V 20 _hd) (_V 20 (_x2 _hd 129 0xeaac858fad03e3ee4dc791c583d842fb9c335f6b94657ddc8c48efee71 32 0x400000e7))))))) (_J 29 (_J 12 (_J 21 _l18 (_J 21 (_C 7 (-1) _l1 _l13) (_J 21 (_V 15 (_x0 _h6 225 0x1)) _l14))) (_J 12 (_J 21 (_V 16 (_x0 _h7 160 0x98364835d00100000000000d)) (_J 21 (_C 7 (-1) _l1 _l13) (_J 21 _l29 _l30))) (_J 21 (_V 14 (_x0 _hc 209 0x1)) (_J 21 (_C 7 (-1) _l1 _l13) (_J 21 _l31 _l21))))) (_J 12 (_J 21 _l16 (_J 21 (_C 7 (-1) _l1 _l17) (_J 21 (_V 16 (_x2 _h6 224 0x24372803 16 0x1)) _l14))) (_J 12 (_J 21 _l16 (_J 21 (_C 7 (-1) _l1 _l17) (_J 21 _l29 _l30))) (_J 21 _l16 (_J 21 (_C 7 (-1) _l1 _l17) (_J 21 _l31 _l21))))))) (_J 29 (_J 12 (_J 21 _l8 (_J 21 (_C 7 (-1) _l1 _l6) (_J 21 (_J 35 _l22 (_V 23 0x1cdd20d728c4c4c0c8bc30b994a25c94488d2085907f286ccc68c8611055b038902f2820c41f60152010100807e0281)) (_V 19 0xc4d9d8c4dcc0f8bc30b8eca1e495f07dd86c8468f86070549040903c902dd820dc1c500805a0281)))) (_J 12 (_J 21 _l8 (_J 21 (_C 7 (-1) _l1 _l6) (_J 21 (_V 20 0x3370a36203520331e310430022e202a01290f250524101c1e1b0610060f060a1e0804070a023c01) (_V 20 0x336203520331e310430022e202a01290f250524101c1e1b0a150610060f060a1e08040714023c01)))) (_J 21 _l8 (_J 21 (_C 7 (-1) _l1 _l23) (_J 21 (_V 20 0x2437503604357c347833042e1f2c7c2a02293c25161e181d161a07161f120c0f0c0a090750027801) (_V 20 0x243604357c347833042e1f2c7c2a02293c25161e181d161a07165c151f120c0f0c0b0907ac027801)))))) (_J 29 (_J 12 (_J 21 _l7 (_J 21 (_C 7 (-1) _l1 _l24) (_J 21 (_J 35 _l22 (_V 25 0xa376e3598314a304b2f122e9728e2251b236c21961f01300a6d2c6260599855304288380830d82c04c02884a0701440a15b01018080bd0281)) (_V 20 0xc4d8ecc4dcc0f8bc30b8eca1e495f07c1c75d86cf861085870551440903c902dd820dc1c500805a0281)))) (_J 12 (_J 21 _l7 (_J 21 (_C 7 (-1) _l1 _l24) (_J 21 (_V 22 0x2c3778362e358c342e330a31062e172cba2a0d295025171e2f1c141b211617121710120f120a14087802b401) (_V 20 _he)))) (_J 21 _l7 (_J 21 (_C 7 (-1) _l1 (_V 21 (_x0 _h3 176 0x2e0d01060301031f08010b0500031d0d153a0703))) (_J 21 (_V 20 (_x2 _h1 81 0x91b941b011a9f1a1702120c168c1a8281839c078a9d8f818b0306878005 25 0x7)) (_V 20 (_x2 _he 265 0x1001f 72 0x3010c061e00000000000d))))))) (_C 18 0 (_V 3 0x2330132011d) (_J 12 (_J 21 _l25 (_J 21 _l25 (_J 21 (_J 35 (_V 24 0x123814370235083304310a300d2f022e122d01280e25042310221a1f0d18041610100e0f180d060a0a07300610031c01) (_V 24 0x1c38623594336431192f062e3e2d4b28642509232421321f341b1918641622153210360e120b34086c0524040202fc01)) (_V 20 0x34376e3502311f2f062e6e2d392858253e1f561d041b1f1858160e153e10120f120b04080a02b401)))) (_J 12 (_J 21 (_V 19 0x33362e332c31172f082e15286e2763252e1f371c2a1b17182c162a152e10180f180a2a08f001) (_J 21 (_C 7 (-1) (_V 4 0x23901360125011c) (_V 19 0x6e3904382e332c31172f082e15286e272c252e1f2a1b17182c162a152e10180f180a2a08f001)) (_J 21 (_V 20 (_x2 _he 96 0xe2a023e023e06001a090235063f031f0c153b010303011c0a3b03 25 0xbf)) (_V 20 (_x2 _he 256 0x1000300010007 72 0x3010c061e00000000000d))))) (_J 21 _l26 (_J 21 _l26 (_J 21 (_V 20 (_x2 _he 96 0xe2a023e023c063e1a090235063f031f0c153b010303011c0a3b03 25 0xbf)) (_V 20 (_x2 _he 256 0x1000302013e07 72 0x3010c061e00000000000d))))))))))))
   47
   ⟨⟨⟨⟨⟨(hDeq).le, ⟨(hDeq).ge, hH⟩⟩, ⟨⟨(hSeq).le, (hSeq).ge⟩, ⟨(hVeq).le, (hVeq).ge⟩⟩⟩, ⟨⟨ha, ⟨(hcf).le, (hcf).ge⟩⟩, ⟨⟨hchg, hchgLo⟩, ⟨(hcr).imp (fun _x => ⟨⟨((_x).1).le, ((_x).1).ge⟩, (_x).2⟩) (fun _x => (_x).imp (fun _x => ⟨⟨((_x).1).le, ((_x).1).ge⟩, (_x).2⟩) (fun _x => ⟨⟨((_x).1).le, ((_x).1).ge⟩, (_x).2⟩)), (hdeq).le⟩⟩⟩⟩, ⟨⟨⟨(hdeq).ge, ⟨hdl, hep0⟩⟩, ⟨⟨hep1, (hff).le⟩, ⟨(hff).ge, hg⟩⟩⟩, ⟨⟨⟨(hg1c).imp (fun _x => ⟨⟨((_x).1).le, ((_x).1).ge⟩, ⟨((_x).2).le, ((_x).2).ge⟩⟩) (fun _x => (_x).imp (fun _x => ⟨⟨((_x).1).le, ((_x).1).ge⟩, ⟨((_x).2).le, ((_x).2).ge⟩⟩) (fun _x => (_x).imp (fun _x => ⟨⟨((_x).1).le, ((_x).1).ge⟩, ⟨⟨(((_x).2).1).le, (((_x).2).1).ge⟩, ⟨(((_x).2).2).le, (((_x).2).2).ge⟩⟩⟩) (fun _x => ⟨(_x).1, ⟨⟨(((_x).2).1).le, (((_x).2).1).ge⟩, ⟨(((_x).2).2).le, (((_x).2).2).ge⟩⟩⟩))), hh⟩, ⟨(hloss).le, (hloss).ge⟩⟩, ⟨⟨hm, hmcap⟩, ⟨hmp, ho⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(hpb).imp (fun _x => ⟨(_x).1, ⟨((_x).2).le, ((_x).2).ge⟩⟩) (fun _x => (_x).imp (fun _x => ⟨(_x).1, ⟨((_x).2).le, ((_x).2).ge⟩⟩) (fun _x => ⟨(_x).1, ⟨((_x).2).le, ((_x).2).ge⟩⟩)), ⟨(hpe).imp (fun _x => _x) (fun _x => ⟨(_x).le, (_x).ge⟩), (hpeq).le⟩⟩, ⟨⟨(hpeq).ge, (hratio).le⟩, ⟨(hratio).ge, hrg⟩⟩⟩, ⟨⟨⟨hsc, (hsf).le⟩, ⟨(hsf).ge, hwp⟩⟩, ⟨⟨(hwr).le, (hwr).ge⟩, ⟨hyd, hyy0⟩⟩⟩⟩, ⟨⟨⟨hyy1, ⟨hzd, _bad⟩⟩, ⟨⟨(le_refl (0 : ℤ)), (le_refl (0 : ℤ))⟩, ⟨(le_refl (0 : ℤ)), (le_refl (0 : ℤ))⟩⟩⟩, ⟨⟨⟨(le_refl (0 : ℤ)), (le_refl (0 : ℤ))⟩, ⟨(le_refl (0 : ℤ)), (le_refl (0 : ℤ))⟩⟩, ⟨⟨(le_refl (0 : ℤ)), (le_refl (0 : ℤ))⟩, ⟨(le_refl (0 : ℤ)), (le_refl (0 : ℤ))⟩⟩⟩⟩⟩⟩
   (by decide +kernel)
private theorem uCVy
  (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb:ℤ)
  (ha:a=0) (hh:0≤h) (ho:0≤o) (hg:0≤g) (hg1_0:0≤g1)
  (hyd:0≤yd) (hzd:0≤zd) (hP:0≤P) (hwp:0≤wp) (hm:0≤m) (hmcap:m≤2*th)
  (hyy:yy=0∨yy=1) (hff:a+h=2*o+yy) (hsf:o=2*e2+zz) (hwr:th=o+2*g)
  (hep:2*ep-m=0∨2*ep-m=1) (hdl:2*ep≤k)
  (hsc:(2*m≤th∧loss≤0)∨(th≤2*m∧loss≤2*m-th))
  (hpe:(ep≤th-m∧ep≤a+2*R)∨th-m-a=2*R)
  (hmp:g-R-pb≤P)
  (hpb:(th-ep-h≤0∧pb=0)∨(0≤th-ep-h∧2*pb-(th-ep-h)=0)∨(0≤th-ep-h∧2*pb-(th-ep-h)=1))
  (hcf:P=e2+2*wp)
  (hcr:(wp=g+zd∧g+zd≤g1+yd)∨(wp=g1+yd∧g1+yd≤g+zd)∨(g+zd=g1+yd∧g+zd≤wp))
  (hpeq:fw=wp+(R-g1)) (hdeq:k=2*kr)
  (hloss:loss = -(o+2*fw)) (hDeq:x=e2+wp) (hVeq:Vv=kr-2*x)
  (hSeq:sc=k+R-g1)
  (hres:0≤a+zz+4*sc)
  (chg H az:ℤ) (hH:16≤H) (hchg:0≤chg) (hchgLo:g1-H≤chg)
  (hratio:4*az=zd+4*x+3*Vv-sc-zz)
  (hg1c:(g1=0∧zz=0)∨(g1=H∧zd=0∧zz=1)∨(2*H≤g1∧zd=0∧zz=1))
  (hrg:16*az≤5*H∨6*H≤16*az):
  11*(g1-R)≤3*k+30*x+6*zz+3*chg+(0):=by
 suffices hgoal:11*(g1-R)-(3*k+30*x+6*zz+3*chg)≤0 by linarith only[hgoal]
 have hyy0:0≤yy:=by rcases hyy with h | h<;>omega
 have hyy1:yy≤1:=by rcases hyy with h | h<;>omega
 have hep0:0≤2*ep-m:=by rcases hep with h | h<;>omega
 have hep1:2*ep-m≤1:=by rcases hep with h | h<;>omega
 by_contra! _bad
 let _l0 := _V 15 0x6d390c3201680aaad0a004950082d0788072006080488040902d041c100c05a0281
 let _l1 := _V 13 0x273910330432582a3c28032520212c1e101a0c0b03070c037801
 let _l2 := _V 18 _hf
 let _l3 := _V 22 (_x0 _h8 78 0x16082e0d4e0a791b491d401f431833092d0b4b04da3bc5390f0a001f000300010001000f)
 let _l4 := _V 18 _hg
 let _l5 := _V 18 _hh
 let _l6 := _V 18 0x273b683a1039783810370432882d082c3c28082703251020441e0c0b13070c0368027801
 let _l7 := _V 17 _hi
 let _l8 := _V 17 _hj
 let _l9 := _V 17 0x9393c350e3404320e2b1e280325101e3c1d0e1b201820160c0b3c090b080c037801
 let _l10 := _V 16 (_x0 _hi 208 0x273b7f010002000f)
 let _l11 := _V 16 (_x0 _hj 224 0x273a7f02000f)
 let _l12 := _V 4 0x23e013b0128011e
 let _l13 := _V 14 0x273910340432782a3c2803253c1e081b201808120c0b13070c037801
 let _l14 := _V 24 0xa73a5038b835ac34843324325031b82fe02b01640aa06c9404202a101700a7805c029d841a5418b8155c126c0c01700a249c1db00cf00810e0281
 let _l15 := _V 21 0xc33b01d80ae880e409602b802380add00d040cc50c809602ad102c012c0aa03c94808404b029e101a20123c0b4f073c0301d80a080960281
 let _l16 := _V 21 0xc33a203902580ae008e02b740341033143202580ab440b004b02a80f252021012c0a784068076029820123c0b4f073c0303b00a080960281
 let _l17 := _V 20 0x753b01080ae805a02b801680adc30c880bc05a02adb428102709253020201ff41e20151012240b5907240301080a0805a0281
 let _l18 := _V 7 _hk
 let _l19 := _V 7 _hl
 let _l20 := _V 21 _hm
 let _l21 := _V 20 0xb03e313d58381033043258312c2f2c2b1c29032520212c1f161b101a2c1516120c0b2f070c037801
 let _l22 := _V 20 0xe83e4d3d58381033043258313a2f2c2b38290325202102203a1f101a3a151e120c0b3d070c037801
 let _l23 := _V 18 _hn
 let _l24 := _V 19 0x1b391835043304320c2b402a302803250821201e181d081c041a18180c0b180903070c037801
 let _l25 := _V 18 _ho
 let _l26 := _V 18 (_x0 _ho 235 0x1e000d)
 let _l27 := _V 18 _hp
 let _l28 := _V 15 0x273a10330432582a3c28032520212c1e101a0c180c0c03070c030c027801
 exact _go 24 (_B 13 (_B 6 (_B 3 (_B 1 (_L H) (_B 2 (_L P) (_L R))) (_B 4 (_L Vv) (_B 5 (_L a) (_L az)))) (_B 9 (_B 7 (_L chg) (_B 8 (_L e2) (_L ep))) (_B 11 (_B 10 (_L fw) (_L g)) (_B 12 (_L g1) (_L h))))) (_B 20 (_B 16 (_B 14 (_L k) (_B 15 (_L kr) (_L loss))) (_B 18 (_B 17 (_L m) (_L o)) (_B 19 (_L pb) (_L sc)))) (_B 23 (_B 21 (_L th) (_B 22 (_L wp) (_L x))) (_B 25 (_B 24 (_L yd) (_L yy)) (_B 26 (_L zd) (_L zz))))))
   (_B 33 (_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_le (_v 22) (_a (_v 7) (_v 21)))) (_L (_le (_a (_v 7) (_v 21)) (_v 22)))) (_B 3 (_L (_le (_n 16) (_v 0))) (_L (_le (_v 19) (_s (_a (_v 13) (_v 2)) (_v 11)))))) (_B 6 (_B 5 (_L (_le (_s (_a (_v 13) (_v 2)) (_v 11)) (_v 19))) (_L (_le (_v 3) (_s (_v 14) (_m 2 (_v 22)))))) (_B 7 (_L (_le (_s (_v 14) (_m 2 (_v 22))) (_v 3))) (_L (_le (_v 4) (_n 0)))))) (_B 12 (_B 10 (_B 9 (_L (_p (_v 4))) (_L (_le (_v 1) (_a (_v 7) (_m 2 (_v 21)))))) (_B 11 (_L (_le (_a (_v 7) (_m 2 (_v 21))) (_v 1))) (_L (_p (_v 6))))) (_B 14 (_B 13 (_L (_le (_s (_v 11) (_v 0)) (_v 6))) (_L (_al (_bo (_bo (_le (_v 21) (_a (_v 10) (_v 25))) (_le (_a (_v 10) (_v 25)) (_v 21))) (_le (_a (_v 10) (_v 25)) (_a (_v 11) (_v 23)))) (_al (_bo (_bo (_le (_v 21) (_a (_v 11) (_v 23))) (_le (_a (_v 11) (_v 23)) (_v 21))) (_le (_a (_v 11) (_v 23)) (_a (_v 10) (_v 25)))) (_bo (_bo (_le (_a (_v 10) (_v 25)) (_a (_v 11) (_v 23))) (_le (_a (_v 11) (_v 23)) (_a (_v 10) (_v 25)))) (_le (_a (_v 10) (_v 25)) (_v 21))))))) (_B 15 (_L (_le (_v 13) (_m 2 (_v 14)))) (_L (_le (_m 2 (_v 14)) (_v 13))))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L (_le (_m 2 (_v 8)) (_v 13))) (_L (_al (_bo (_le (_s (_m 2 (_v 8)) (_v 16)) (_n 0)) (_le (_n 0) (_s (_m 2 (_v 8)) (_v 16)))) (_bo (_le (_s (_m 2 (_v 8)) (_v 16)) (_n 1)) (_le (_n 1) (_s (_m 2 (_v 8)) (_v 16))))))) (_B 19 (_L (_p (_s (_m 2 (_v 8)) (_v 16)))) (_L (_le (_s (_m 2 (_v 8)) (_v 16)) (_n 1))))) (_B 22 (_B 21 (_L (_le (_a (_v 4) (_v 12)) (_a (_m 2 (_v 17)) (_v 24)))) (_L (_le (_a (_m 2 (_v 17)) (_v 24)) (_a (_v 4) (_v 12))))) (_B 23 (_L (_p (_v 10))) (_L (_p (_v 11)))))) (_B 28 (_B 26 (_B 25 (_L (_al (_bo (_bo (_le (_v 11) (_n 0)) (_le (_n 0) (_v 11))) (_bo (_le (_v 26) (_n 0)) (_le (_n 0) (_v 26)))) (_al (_bo (_bo (_le (_v 11) (_v 0)) (_le (_v 0) (_v 11))) (_bo (_bo (_le (_v 25) (_n 0)) (_le (_n 0) (_v 25))) (_bo (_le (_v 26) (_n 1)) (_le (_n 1) (_v 26))))) (_bo (_le (_m 2 (_v 0)) (_v 11)) (_bo (_bo (_le (_v 25) (_n 0)) (_le (_n 0) (_v 25))) (_bo (_le (_v 26) (_n 1)) (_le (_n 1) (_v 26)))))))) (_L (_le (_v 15) (_g (_a (_v 17) (_m 2 (_v 9))))))) (_B 27 (_L (_le (_g (_a (_v 17) (_m 2 (_v 9)))) (_v 15))) (_L (_p (_v 16))))) (_B 30 (_B 29 (_L (_le (_v 16) (_m 2 (_v 20)))) (_L (_le (_s (_s (_v 10) (_v 2)) (_v 18)) (_v 1)))) (_B 31 (_L (_p (_v 17))) (_B 32 (_L (_al (_bo (_le (_s (_s (_v 20) (_v 8)) (_v 12)) (_n 0)) (_bo (_le (_v 18) (_n 0)) (_le (_n 0) (_v 18)))) (_al (_bo (_p (_s (_s (_v 20) (_v 8)) (_v 12))) (_bo (_le (_s (_m 2 (_v 18)) (_s (_s (_v 20) (_v 8)) (_v 12))) (_n 0)) (_le (_n 0) (_s (_m 2 (_v 18)) (_s (_s (_v 20) (_v 8)) (_v 12)))))) (_bo (_p (_s (_s (_v 20) (_v 8)) (_v 12))) (_bo (_le (_s (_m 2 (_v 18)) (_s (_s (_v 20) (_v 8)) (_v 12))) (_n 1)) (_le (_n 1) (_s (_m 2 (_v 18)) (_s (_s (_v 20) (_v 8)) (_v 12))))))))) (_L (_al (_bo (_le (_v 8) (_s (_v 20) (_v 16))) (_le (_v 8) (_a (_v 4) (_m 2 (_v 2))))) (_bo (_le (_s (_s (_v 20) (_v 16)) (_v 4)) (_m 2 (_v 2))) (_le (_m 2 (_v 2)) (_s (_s (_v 20) (_v 16)) (_v 4)))))))))))) (_B 49 (_B 41 (_B 37 (_B 35 (_B 34 (_L (_le (_v 9) (_a (_v 21) (_s (_v 2) (_v 11))))) (_L (_le (_a (_v 21) (_s (_v 2) (_v 11))) (_v 9)))) (_B 36 (_L (_le (_m 4 (_v 5)) (_s (_s (_a (_a (_v 25) (_m 4 (_v 22))) (_m 3 (_v 3))) (_v 19)) (_v 26)))) (_L (_le (_s (_s (_a (_a (_v 25) (_m 4 (_v 22))) (_m 3 (_v 3))) (_v 19)) (_v 26)) (_m 4 (_v 5)))))) (_B 39 (_B 38 (_L (_p (_a (_a (_v 4) (_v 26)) (_m 4 (_v 19))))) (_L (_al (_le (_m 16 (_v 5)) (_m 5 (_v 0))) (_le (_m 6 (_v 0)) (_m 16 (_v 5)))))) (_B 40 (_L (_al (_bo (_le (_m 2 (_v 16)) (_v 20)) (_le (_v 15) (_n 0))) (_bo (_le (_v 20) (_m 2 (_v 16))) (_le (_v 15) (_s (_m 2 (_v 16)) (_v 20)))))) (_L (_le (_v 17) (_a (_m 2 (_v 7)) (_v 26))))))) (_B 45 (_B 43 (_B 42 (_L (_le (_a (_m 2 (_v 7)) (_v 26)) (_v 17))) (_L (_p (_v 21)))) (_B 44 (_L (_le (_v 20) (_a (_v 17) (_m 2 (_v 10))))) (_L (_le (_a (_v 17) (_m 2 (_v 10))) (_v 20))))) (_B 47 (_B 46 (_L (_p (_v 23))) (_L (_al (_bo (_le (_v 24) (_n 0)) (_le (_n 0) (_v 24))) (_bo (_le (_v 24) (_n 1)) (_le (_n 1) (_v 24)))))) (_B 48 (_L (_p (_v 24))) (_L (_le (_v 24) (_n 1))))))) (_B 57 (_B 53 (_B 51 (_B 50 (_L (_p (_v 25))) (_L (_lt (_n 0) (_s (_m 11 (_s (_v 11) (_v 2))) (_a (_a (_a (_m 3 (_v 13)) (_m 30 (_v 22))) (_m 6 (_v 26))) (_m 3 (_v 6))))))) (_B 52 (_L (_p (_n 0))) (_L (_p (_n 0))))) (_B 55 (_B 54 (_L (_p (_n 0))) (_L (_p (_n 0)))) (_B 56 (_L (_p (_n 0))) (_L (_p (_n 0)))))) (_B 61 (_B 59 (_B 58 (_L (_p (_n 0))) (_L (_p (_n 0)))) (_B 60 (_L (_p (_n 0))) (_L (_p (_n 0))))) (_B 63 (_B 62 (_L (_p (_n 0))) (_L (_p (_n 0)))) (_B 64 (_L (_p (_n 0))) (_B 65 (_L (_p (_n 0))) (_L (_p (_n 0))))))))))
   (_J 39 (_J 32 (_J 31 (_J 13 (_J 24 _l1 (_J 24 (_C 7 (-1) _l12 (_V 13 0x583e053d10330432582a102803252021101a0c0b03070c037801)) (_V 20 0x5242babc332432b03002c00aa808702a8052501780a86c07d6071606ef069b062c0516041b032ac20500db00810e0281))) (_J 13 (_J 24 _l1 (_J 24 _l10 _l11)) (_J 24 (_V 16 0x27397838783710340432782d3c2803253c1e081b581708120c0b13070c037801) (_J 24 _l7 _l8)))) (_J 31 (_J 13 (_J 24 _l13 (_J 24 (_C 7 (-1) _l12 _l21) _l28)) (_J 13 (_J 24 _l13 (_J 24 _l10 _l11)) (_J 24 _l13 (_J 24 _l7 _l8)))) (_J 13 (_J 24 _l1 (_J 24 (_C 7 (-1) _l12 _l21) _l28)) (_J 13 (_J 24 _l1 (_J 24 _l10 _l11)) (_J 24 _l1 (_J 24 _l7 _l8)))))) (_J 31 (_J 13 (_J 24 _l9 (_J 24 _l4 _l5)) (_J 13 (_J 24 _l9 (_J 24 _l6 (_V 22 0x5a3aa239be38a23737330a32583001600ab544b258a01c9db885607cdc6805f829858140e131e101e0c580802de0a0804b0281))) (_J 24 _l9 (_J 24 (_V 22 0x168ec05802baa23901600ae2f8dcdccc28c960c005802ad512c962807276e21581f371a58140e131e101e0b580801600a0804b0281) (_V 21 (_xL _hj 64 0 0x4e1d64053f0d23040c3f06056f041c16671f1a17b711740d13080c03bc027801)))))) (_J 31 (_J 13 (_J 24 _l20 (_J 24 _l4 _l5)) (_J 13 (_J 24 (_V 14 0x75390c3201680aaad0a0409c2494c082d07840718060902ce41c900c05a0281) (_J 24 _l6 _l25)) (_J 24 (_V 21 (_x0 _hm 318 0xf)) (_J 24 _l17 _l26)))) (_J 13 (_J 24 _l20 (_J 24 _l4 _l5)) (_J 13 (_J 24 _l1 (_J 24 _l6 _l25)) (_J 24 (_V 19 0x27397837043278314c2f3c2b3c28032510204c1f981e161b20184c1526120c0b5f070c037801) (_J 24 _l17 _l26))))))) (_J 32 (_J 31 (_J 13 (_J 24 _l23 (_J 24 (_C 7 (-1) _l12 (_V 16 _hq)) (_V 19 0x273a58381033043258312c2b3c28032520213c203a1b101a0c181e120c0c03070c030c027801))) (_J 13 (_J 24 (_V 20 0x233908350c330432042b502a3828032518211020281e081d0c1a081808120c0b080903070c037801) (_J 24 (_V 21 _hr) (_V 21 0x9ce930e5e0e130dc40d010c8c4c310b498b0f0a00c942c80c47ec060c4502c4c30307820300c05502827801))) (_J 24 (_V 17 0x27390c3404330432702a3c2803250821381e021c041a181806120c0b0f070c037801) (_J 24 (_V 21 (_x0 _hr 266 0x2f000d)) (_V 21 (_x0 _hf 73 0x3a9d7775d08f4539604b193fc67ad0ee250c000010004003e87ca804622c16d91450001000024001)))))) (_J 31 (_J 13 (_J 24 _l23 (_J 24 (_C 7 (-1) _l12 _l22) (_V 22 0x273a58381033043258313a2f2c2b3c280325202102203a1f741e101a0c183a151e120c0c3d070c030c027801))) (_J 13 (_J 24 (_V 22 0x1f39083508330432082f082b482a3428032510210820341e101d081a1018081508120c0b10090b070c037801) (_J 24 (_V 19 (_x0 _hi 59 0x4e76b0749e06a01ca016b80af03c7034b6105812160a287e4808301000001)) (_V 21 0x30ce880e408e02b8203740341033143202580ab440b004b02a80f252021012c0a784068085029820123c0c4f073c0303ec0a080960281))) (_J 24 (_V 18 (_x0 _hn 270 0xf)) (_J 24 _l15 _l16)))) (_J 13 (_J 24 (_V 18 0xc33901c00ae010d130cc50c807002b1e02b012c0aa03c9660865871306820600848f02c4c1cf00c0960281) (_J 24 (_C 7 (-1) _l12 _l22) (_V 20 (_x0 (_xL _hn 32 318 0x3) 0 0x10281064b42cb41095acb81805a0281)))) (_J 13 (_J 24 (_V 14 0x2439163304324c2a3c282c211620261e011b161a17120c100c0b7801) (_J 24 (_V 19 0x273b603a08397838083710340432802d042c3c2804270325401e08120c0b13070c0360027801) (_V 19 0x273a08397838083710340432802d042c3c2804270325401e6c1808120c0c13070c03cc027801))) (_J 24 (_V 17 0x273958371033043258312c2b3c28032520213c203a1b101a1e120c0b03070c037801) (_J 24 _l15 _l16)))))) (_J 31 (_J 13 (_J 24 _l24 (_J 24 (_J 38 (_J 46 (_J 17 (_E (_a (_s (_s (_a (_s (_g (_v 2)) (_v 7)) (_v 8)) (_v 10)) (_v 16)) (_v 20)) 0 _l18 _l19) _l3) (_J 17 (_E (_a (_s (_s (_a (_s (_g (_v 2)) (_v 7)) (_v 8)) (_v 10)) (_v 16)) (_v 20)) 0 _l18 _l19) _l3)) (_V 23 0x163d8a399835323419330632192b3228092624233221981d191a2218360f660d120c980932086c0524040202fc01)) (_V 19 0xc4ea20d500d0b0cc30c910adc0a02495608620746070b068706090322024dc20900c500805a0281))) (_J 13 (_J 24 _l24 (_J 24 (_V 16 0x243b4c3a78380432782d3c2816203c1e0b1c011b0c120c100c0b16074c027801) (_V 18 0x123a02393c38023702323e2d012c1e280b201f1e051c2e1806120610060c0b0756023c01))) (_J 24 (_V 17 (_x0 _hn 56 0x1d4f94a08257ecff3cfa81d44a69800400000000e0011000a0087000a02800001)) (_J 24 (_V 18 0x6d3be83a01680ae005a02b70c3201680ab6d0a004950082d078807080488040902d041c100fa00805a0281) _l2)))) (_J 31 (_J 13 (_J 24 _l0 (_J 24 (_J 38 (_J 46 (_J 17 (_E (_a (_s (_s (_a (_s (_g (_v 2)) (_v 7)) (_v 8)) (_v 10)) (_v 16)) (_v 20)) 0 _l18 _l19) _l3) (_J 17 (_E (_a (_s (_s (_a (_s (_g (_v 2)) (_v 7)) (_v 8)) (_v 10)) (_v 16)) (_v 20)) 0 _l18 _l19) (_V 25 _hs))) (_V 27 0x28edb8e660d528d12ccc48ca60be5caf88a06c99b08e588404c029e01300a752c6998626055304a883c0834d83004c02894e0701440a15b01018080bd0281)) _l14)) (_J 13 (_J 24 _l0 (_J 24 (_V 22 0x2c3b783a2e398c382e370a3506320a2fba2d0d2c50281720711e141d0a1517121210120b140921077802b401) (_V 22 0xb0e8b8e630e0b8dc28d418c828bee8b434b140a05c81c4785076286028545c48484048305024841c0408282b401))) (_J 24 _l0 (_J 24 _l27 _l2)))) (_J 13 (_J 24 _l0 (_J 24 (_C 7 (-1) _l12 (_J 38 (_J 46 (_J 17 (_E (_a (_s (_s (_a (_s (_g (_v 2)) (_v 7)) (_v 8)) (_v 10)) (_v 16)) (_v 20)) 0 (_V 7 (_x0 _hk 96 0x1)) (_V 7 (_x0 _hl 96 0x1))) (_V 25 (_x2 _hs 363 0xfe28003 144 0x5040f03020e14020a051e3e0c01))) (_J 17 (_E (_a (_s (_s (_a (_s (_g (_v 2)) (_v 7)) (_v 8)) (_v 10)) (_v 16)) (_v 20)) 0 (_V 7 (_x0 _hk 96 0x1)) (_V 7 (_x0 _hl 96 0x1))) (_V 25 (_x0 _hs 144 0x7f000102051e011602080c07070f011003131a0f03020e14020a051e3e0c01)))) (_V 25 0x6602bea83d8838103304327031662f442b78290626182320211220661f011b101a181866153312240f0c0c780748051804a801))) _l14)) (_J 13 (_J 24 _l0 (_J 24 (_V 18 (_x0 _hp 217 0x1001f)) (_V 20 0x123a02393c38023702320a2f3e2d012c1e280b200a1f331e2e180a150b120610060c150756023c01))) (_J 24 _l0 (_J 24 _l27 _l2))))))))
   51
   ⟨⟨⟨⟨⟨⟨(hDeq).le, (hDeq).ge⟩, ⟨hH, (hSeq).le⟩⟩, ⟨⟨(hSeq).ge, (hVeq).le⟩, ⟨(hVeq).ge, (ha).le⟩⟩⟩, ⟨⟨⟨(ha).ge, (hcf).le⟩, ⟨(hcf).ge, hchg⟩⟩, ⟨⟨hchgLo, (hcr).imp (fun _x => ⟨⟨((_x).1).le, ((_x).1).ge⟩, (_x).2⟩) (fun _x => (_x).imp (fun _x => ⟨⟨((_x).1).le, ((_x).1).ge⟩, (_x).2⟩) (fun _x => ⟨⟨((_x).1).le, ((_x).1).ge⟩, (_x).2⟩))⟩, ⟨(hdeq).le, (hdeq).ge⟩⟩⟩⟩, ⟨⟨⟨⟨hdl, (hep).imp (fun _x => ⟨(_x).le, (_x).ge⟩) (fun _x => ⟨(_x).le, (_x).ge⟩)⟩, ⟨hep0, hep1⟩⟩, ⟨⟨(hff).le, (hff).ge⟩, ⟨hg, hg1_0⟩⟩⟩, ⟨⟨⟨(hg1c).imp (fun _x => ⟨⟨((_x).1).le, ((_x).1).ge⟩, ⟨((_x).2).le, ((_x).2).ge⟩⟩) (fun _x => (_x).imp (fun _x => ⟨⟨((_x).1).le, ((_x).1).ge⟩, ⟨⟨(((_x).2).1).le, (((_x).2).1).ge⟩, ⟨(((_x).2).2).le, (((_x).2).2).ge⟩⟩⟩) (fun _x => ⟨(_x).1, ⟨⟨(((_x).2).1).le, (((_x).2).1).ge⟩, ⟨(((_x).2).2).le, (((_x).2).2).ge⟩⟩⟩)), (hloss).le⟩, ⟨(hloss).ge, hm⟩⟩, ⟨⟨hmcap, hmp⟩, ⟨ho, ⟨(hpb).imp (fun _x => ⟨(_x).1, ⟨((_x).2).le, ((_x).2).ge⟩⟩) (fun _x => (_x).imp (fun _x => ⟨(_x).1, ⟨((_x).2).le, ((_x).2).ge⟩⟩) (fun _x => ⟨(_x).1, ⟨((_x).2).le, ((_x).2).ge⟩⟩)), (hpe).imp (fun _x => _x) (fun _x => ⟨(_x).le, (_x).ge⟩)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(hpeq).le, (hpeq).ge⟩, ⟨(hratio).le, (hratio).ge⟩⟩, ⟨⟨hres, hrg⟩, ⟨hsc, (hsf).le⟩⟩⟩, ⟨⟨⟨(hsf).ge, hwp⟩, ⟨(hwr).le, (hwr).ge⟩⟩, ⟨⟨hyd, (hyy).imp (fun _x => ⟨(_x).le, (_x).ge⟩) (fun _x => ⟨(_x).le, (_x).ge⟩)⟩, ⟨hyy0, hyy1⟩⟩⟩⟩, ⟨⟨⟨⟨hzd, _bad⟩, ⟨(le_refl (0 : ℤ)), (le_refl (0 : ℤ))⟩⟩, ⟨⟨(le_refl (0 : ℤ)), (le_refl (0 : ℤ))⟩, ⟨(le_refl (0 : ℤ)), (le_refl (0 : ℤ))⟩⟩⟩, ⟨⟨⟨(le_refl (0 : ℤ)), (le_refl (0 : ℤ))⟩, ⟨(le_refl (0 : ℤ)), (le_refl (0 : ℤ))⟩⟩, ⟨⟨(le_refl (0 : ℤ)), (le_refl (0 : ℤ))⟩, ⟨(le_refl (0 : ℤ)), ⟨(le_refl (0 : ℤ)), (le_refl (0 : ℤ))⟩⟩⟩⟩⟩⟩⟩
   (by decide +kernel)
private theorem uCVw
  (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb:ℤ)
  (ha:1≤a) (hh:0≤h) (ho:0≤o) (hg:0≤g) (hg1_0:0≤g1)
  (hyd:0≤yd) (hzd:0≤zd) (hP:0≤P) (hwp:0≤wp) (hm:0≤m) (hmcap:m≤2*th)
  (hyy:yy=0∨yy=1) (hff:a+h=2*o+yy) (hsf:o=2*e2+zz) (hwr:th=o+2*g)
  (hep:2*ep-m=0∨2*ep-m=1) (hdl:2*ep≤k)
  (hsc:(2*m≤th∧loss≤0)∨(th≤2*m∧loss≤2*m-th))
  (hpe:(ep≤th-m∧ep≤a+2*R)∨th-m-a=2*R)
  (hmp:g-R-pb≤P)
  (hpb:(th-ep-h≤0∧pb=0)∨(0≤th-ep-h∧2*pb-(th-ep-h)=0)∨(0≤th-ep-h∧2*pb-(th-ep-h)=1))
  (hcf:P=e2+2*wp)
  (hcr:(wp=g+zd∧g+zd≤g1+yd)∨(wp=g1+yd∧g1+yd≤g+zd)∨(g+zd=g1+yd∧g+zd≤wp))
  (hpeq:fw=wp+(R-g1)) (hdeq:k=2*kr)
  (hloss:loss = -(o+2*fw)) (hDeq:x=e2+wp) (hVeq:Vv=kr-2*x)
  (hSeq:sc=k+R-g1)
  (hres:0≤a+zz+4*sc)
  (chg H az:ℤ) (hH:16≤H) (hchg:0≤chg) (hchgLo:g1-H≤chg)
  (hratio:4*az=zd+4*x+3*Vv-sc-zz)
  (hg1c:(g1=0∧zz=0)∨(g1=H∧zd=0∧zz=1)∨(2*H≤g1∧zd=0∧zz=1))
  (hrg:16*az≤5*H∨6*H≤16*az):
  11*(g1-R)≤3*k+30*x+6*zz+3*chg+(0):=by
 suffices hgoal:11*(g1-R)-(3*k+30*x+6*zz+3*chg)≤0 by linarith only[hgoal]
 have hyy0:0≤yy:=by rcases hyy with h | h<;>omega
 have hyy1:yy≤1:=by rcases hyy with h | h<;>omega
 have hep0:0≤2*ep-m:=by rcases hep with h | h<;>omega
 have hep1:2*ep-m≤1:=by rcases hep with h | h<;>omega
 by_contra! _bad
 let _l0 := _V 16 _ht
 let _l1 := _V 17 0x48392c3308322630982a782858212a20011c2c1a261826132d11180f180a2607f001
 let _l2 := _V 7 0x43e023b01300228011801130107
 let _l3 := _V 19 (_xL _hi 32 0 0x4e1d64053f0d23040c3f00001a13151400094b05740258027801)
 let _l4 := _V 19 (_xL _hj 32 0 0x4e1d64053f0d23040c3f00007200681b15140008af057402bc027801)
 let _l5 := _V 17 0x273a103304321630582a3c2803252021101a16180c1716130c0b13070c030c027801
 let _l6 := _V 13 0x263e013d0b330232262a0b281621061b0b1a0611060f060a3c01
 let _l7 := _V 23 (_x0 _hf 73 0x3a9d741c00840607b06d5833404f753a564320e36d0b7a1ac20800010808340800000078d0080008003b8001)
 let _l8 := _V 23 0x753be83ae83801080adcc0cc30c880c4e8c3a0b440aed0a0249580850080c068e860e84c80449028c41c900fa00805a0281
 let _l9 := _V 20 _hu
 let _l10 := _V 22 (_x0 _h8 159 0xb041706a7053c8da48ea00fa18c19849685a5826d1de29c8785)
 let _l11 := _V 21 0xf8e7b0d520d100cc50c8ecc2d8a20084207fb0750068cc61705fb054ec4ce044f03cf02bb0220c1c0960281
 let _l12 := _V 20 _hv
 let _l13 := _V 21 (_x0 _hi 58 0x9ced60e9a0e020d0bc2170210820c068b06c1c5d2030d0202cfce8e4d834602c00043)
 let _l14 := _V 21 (_x0 _hj 58 0x9ce9a0e020d020cc8c210820c068b06c1c5d2030d0202cfce8e520242825b024001c3)
 let _l15 := _V 21 0x103914351234143304320130122b28282821281d141a151804170415011316110c0f0c0a280813077801
 let _l16 := _V 19 (_x0 _ht 72 0x24394c381633200b5a0217022f18600b29082d3e1a0102025f0d00001b)
 let _l17 := _V 18 (_x0 _ht 96 0x24394c37320a12014803000070021009203a1a0105025f0d)
 let _l18 := _V 18 (_x2 _hj 193 0x139dbf80000024020a008901 26 0xf0101809c82c0018400000039)
 let _l19 := _V 18 (_x0 _hg 48 0x1000f)
 let _l20 := _V 18 (_x0 _hh 48 0xf0007000f)
 let _l21 := _V 18 (_x2 _hg 240 0xf 48 0x1000f)
 let _l22 := _V 18 (_x2 _hh 256 0xf 48 0xf0007000f)
 let _l23 := _V 17 0x11392c35163410330432162b2628032520212c1d161b101a0c0a2c0813070c037801
 let _l24 := _V 17 (_x0 _ht 80 0x2439020105072d0117026a1b2f0310095e3a09013a023505)
 let _l25 := _V 17 (_x0 _ht 80 0x2439020e05072d0117026a1b2f0310095e3a09013a023505)
 let _l26 := _V 16 (_x0 _hq 16 0x3001f00010001)
 exact _go 24 (_B 13 (_B 6 (_B 3 (_B 1 (_L H) (_B 2 (_L P) (_L R))) (_B 4 (_L Vv) (_B 5 (_L a) (_L az)))) (_B 9 (_B 7 (_L chg) (_B 8 (_L e2) (_L ep))) (_B 11 (_B 10 (_L fw) (_L g)) (_B 12 (_L g1) (_L h))))) (_B 20 (_B 16 (_B 14 (_L k) (_B 15 (_L kr) (_L loss))) (_B 18 (_B 17 (_L m) (_L o)) (_B 19 (_L pb) (_L sc)))) (_B 23 (_B 21 (_L th) (_B 22 (_L wp) (_L x))) (_B 25 (_B 24 (_L yd) (_L yy)) (_B 26 (_L zd) (_L zz))))))
   (_B 33 (_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_le (_v 22) (_a (_v 7) (_v 21)))) (_L (_le (_a (_v 7) (_v 21)) (_v 22)))) (_B 3 (_L (_le (_n 16) (_v 0))) (_L (_le (_v 19) (_s (_a (_v 13) (_v 2)) (_v 11)))))) (_B 6 (_B 5 (_L (_le (_s (_a (_v 13) (_v 2)) (_v 11)) (_v 19))) (_L (_le (_v 3) (_s (_v 14) (_m 2 (_v 22)))))) (_B 7 (_L (_le (_s (_v 14) (_m 2 (_v 22))) (_v 3))) (_L (_le (_n 1) (_v 4)))))) (_B 12 (_B 10 (_B 9 (_L (_le (_v 1) (_a (_v 7) (_m 2 (_v 21))))) (_L (_le (_a (_v 7) (_m 2 (_v 21))) (_v 1)))) (_B 11 (_L (_p (_v 6))) (_L (_le (_s (_v 11) (_v 0)) (_v 6))))) (_B 14 (_B 13 (_L (_al (_bo (_bo (_le (_v 21) (_a (_v 10) (_v 25))) (_le (_a (_v 10) (_v 25)) (_v 21))) (_le (_a (_v 10) (_v 25)) (_a (_v 11) (_v 23)))) (_al (_bo (_bo (_le (_v 21) (_a (_v 11) (_v 23))) (_le (_a (_v 11) (_v 23)) (_v 21))) (_le (_a (_v 11) (_v 23)) (_a (_v 10) (_v 25)))) (_bo (_bo (_le (_a (_v 10) (_v 25)) (_a (_v 11) (_v 23))) (_le (_a (_v 11) (_v 23)) (_a (_v 10) (_v 25)))) (_le (_a (_v 10) (_v 25)) (_v 21)))))) (_L (_le (_v 13) (_m 2 (_v 14))))) (_B 15 (_L (_le (_m 2 (_v 14)) (_v 13))) (_L (_le (_m 2 (_v 8)) (_v 13))))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L (_al (_bo (_le (_s (_m 2 (_v 8)) (_v 16)) (_n 0)) (_le (_n 0) (_s (_m 2 (_v 8)) (_v 16)))) (_bo (_le (_s (_m 2 (_v 8)) (_v 16)) (_n 1)) (_le (_n 1) (_s (_m 2 (_v 8)) (_v 16)))))) (_L (_p (_s (_m 2 (_v 8)) (_v 16))))) (_B 19 (_L (_le (_s (_m 2 (_v 8)) (_v 16)) (_n 1))) (_L (_le (_a (_v 4) (_v 12)) (_a (_m 2 (_v 17)) (_v 24)))))) (_B 22 (_B 21 (_L (_le (_a (_m 2 (_v 17)) (_v 24)) (_a (_v 4) (_v 12)))) (_L (_p (_v 10)))) (_B 23 (_L (_p (_v 11))) (_L (_al (_bo (_bo (_le (_v 11) (_n 0)) (_le (_n 0) (_v 11))) (_bo (_le (_v 26) (_n 0)) (_le (_n 0) (_v 26)))) (_al (_bo (_bo (_le (_v 11) (_v 0)) (_le (_v 0) (_v 11))) (_bo (_bo (_le (_v 25) (_n 0)) (_le (_n 0) (_v 25))) (_bo (_le (_v 26) (_n 1)) (_le (_n 1) (_v 26))))) (_bo (_le (_m 2 (_v 0)) (_v 11)) (_bo (_bo (_le (_v 25) (_n 0)) (_le (_n 0) (_v 25))) (_bo (_le (_v 26) (_n 1)) (_le (_n 1) (_v 26))))))))))) (_B 28 (_B 26 (_B 25 (_L (_p (_v 12))) (_L (_le (_v 15) (_g (_a (_v 17) (_m 2 (_v 9))))))) (_B 27 (_L (_le (_g (_a (_v 17) (_m 2 (_v 9)))) (_v 15))) (_L (_p (_v 16))))) (_B 30 (_B 29 (_L (_le (_v 16) (_m 2 (_v 20)))) (_L (_le (_s (_s (_v 10) (_v 2)) (_v 18)) (_v 1)))) (_B 31 (_L (_p (_v 17))) (_B 32 (_L (_al (_bo (_le (_s (_s (_v 20) (_v 8)) (_v 12)) (_n 0)) (_bo (_le (_v 18) (_n 0)) (_le (_n 0) (_v 18)))) (_al (_bo (_p (_s (_s (_v 20) (_v 8)) (_v 12))) (_bo (_le (_s (_m 2 (_v 18)) (_s (_s (_v 20) (_v 8)) (_v 12))) (_n 0)) (_le (_n 0) (_s (_m 2 (_v 18)) (_s (_s (_v 20) (_v 8)) (_v 12)))))) (_bo (_p (_s (_s (_v 20) (_v 8)) (_v 12))) (_bo (_le (_s (_m 2 (_v 18)) (_s (_s (_v 20) (_v 8)) (_v 12))) (_n 1)) (_le (_n 1) (_s (_m 2 (_v 18)) (_s (_s (_v 20) (_v 8)) (_v 12))))))))) (_L (_al (_bo (_le (_v 8) (_s (_v 20) (_v 16))) (_le (_v 8) (_a (_v 4) (_m 2 (_v 2))))) (_bo (_le (_s (_s (_v 20) (_v 16)) (_v 4)) (_m 2 (_v 2))) (_le (_m 2 (_v 2)) (_s (_s (_v 20) (_v 16)) (_v 4)))))))))))) (_B 50 (_B 41 (_B 37 (_B 35 (_B 34 (_L (_le (_v 9) (_a (_v 21) (_s (_v 2) (_v 11))))) (_L (_le (_a (_v 21) (_s (_v 2) (_v 11))) (_v 9)))) (_B 36 (_L (_le (_m 4 (_v 5)) (_s (_s (_a (_a (_v 25) (_m 4 (_v 22))) (_m 3 (_v 3))) (_v 19)) (_v 26)))) (_L (_le (_s (_s (_a (_a (_v 25) (_m 4 (_v 22))) (_m 3 (_v 3))) (_v 19)) (_v 26)) (_m 4 (_v 5)))))) (_B 39 (_B 38 (_L (_p (_a (_a (_v 4) (_v 26)) (_m 4 (_v 19))))) (_L (_al (_le (_m 16 (_v 5)) (_m 5 (_v 0))) (_le (_m 6 (_v 0)) (_m 16 (_v 5)))))) (_B 40 (_L (_al (_bo (_le (_m 2 (_v 16)) (_v 20)) (_le (_v 15) (_n 0))) (_bo (_le (_v 20) (_m 2 (_v 16))) (_le (_v 15) (_s (_m 2 (_v 16)) (_v 20)))))) (_L (_le (_v 17) (_a (_m 2 (_v 7)) (_v 26))))))) (_B 45 (_B 43 (_B 42 (_L (_le (_a (_m 2 (_v 7)) (_v 26)) (_v 17))) (_L (_p (_v 21)))) (_B 44 (_L (_le (_v 20) (_a (_v 17) (_m 2 (_v 10))))) (_L (_le (_a (_v 17) (_m 2 (_v 10))) (_v 20))))) (_B 47 (_B 46 (_L (_p (_v 23))) (_L (_al (_bo (_le (_v 24) (_n 0)) (_le (_n 0) (_v 24))) (_bo (_le (_v 24) (_n 1)) (_le (_n 1) (_v 24)))))) (_B 48 (_L (_p (_v 24))) (_B 49 (_L (_le (_v 24) (_n 1))) (_L (_p (_v 25)))))))) (_B 58 (_B 54 (_B 52 (_B 51 (_L (_lt (_n 0) (_s (_m 11 (_s (_v 11) (_v 2))) (_a (_a (_a (_m 3 (_v 13)) (_m 30 (_v 22))) (_m 6 (_v 26))) (_m 3 (_v 6)))))) (_L (_p (_n 0)))) (_B 53 (_L (_p (_n 0))) (_L (_p (_n 0))))) (_B 56 (_B 55 (_L (_p (_n 0))) (_L (_p (_n 0)))) (_B 57 (_L (_p (_n 0))) (_L (_p (_n 0)))))) (_B 62 (_B 60 (_B 59 (_L (_p (_n 0))) (_L (_p (_n 0)))) (_B 61 (_L (_p (_n 0))) (_L (_p (_n 0))))) (_B 64 (_B 63 (_L (_p (_n 0))) (_L (_p (_n 0)))) (_B 65 (_L (_p (_n 0))) (_B 66 (_L (_p (_n 0))) (_L (_p (_n 0))))))))))
   (_J 39 (_J 32 (_J 31 (_J 12 (_J 23 _l0 (_J 23 (_C 7 (-1) _l2 _l6) _l5)) (_J 12 (_J 23 _l0 (_J 23 (_V 22 (_x2 _hd 94 0x483b1319cab2f250b4d4f118ba1fe005a40024e9ee63e5d7a8232087f0542015d0734010003 33 0xf)) (_V 22 (_x2 _hd 94 0x483a6e3458637e81f80609f64fe3c1d8ba74d808241167943627b6eb323875b738a34010003 32 0xd1)))) (_J 23 _l17 (_J 23 _l3 _l4)))) (_J 31 (_J 12 (_J 23 _l0 (_J 23 (_C 7 (-1) _l2 _l6) _l5)) (_J 12 (_J 23 _l0 (_J 23 _l18 (_V 18 0x273a5838103304321630582d3c2803252021101a1618581716130c0a13070c03b0027801))) (_J 23 _l17 (_J 23 _l3 _l4)))) (_J 12 (_J 23 _l0 (_J 23 (_C 7 (-1) _l2 _l6) _l5)) (_J 12 (_J 23 _l0 (_J 23 _l18 (_V 18 0x273a5838103304321630582d3c2803252021101a1618641716130c0b13070c03bc027801))) (_J 23 _l0 (_J 23 _l3 _l4)))))) (_J 31 (_J 12 (_J 23 _l23 (_J 23 (_V 20 0x1d4ed60e8b0d170cc30c8b0c2c0aad0a02496e084b07c586d7068b04c584890293c1c900d600805a0281) (_V 20 0x1d4e8b0d170cc30c8b0c2c0aad0a02496e084b07c586d7069f05cb04c5848902d3c1c900f500805a0281))) (_J 12 (_J 23 _l23 (_J 23 (_V 20 0x168ec07e82ba013c0ae404b02b8013c0adc28ca68c009a02ad9e2c9628332737209a1f9a132f121e0f1e0a630701fa0a0804b0281) (_V 20 0x168e804f02b9012c0ae004f02b70a329a3002680ab678b258a0cc9cdc82687c08602979a132f121e0f1e0b630704120a0804b0281))) (_J 23 (_V 21 0x7942b902c00adec0d006b02b3343202c00ac6c0c00c302a8112503580a86c07ec06c06b029a01600a580b00295b013580f9c0a014f0a1d100c1860281) (_J 23 (_V 22 0x1d4ec04202bab038b0372c345c330c322c30b02db4280925b8212c1f161b5c1a2c131612240a4f07240301080a0805a0281) (_V 22 0x1d4eac0e2c0dcb0d170cc30c8b0c2c0b6d0a02496e084b07c586d706804b02972c131612240b4f07240302340a0805a0281))))) (_J 31 (_J 12 (_J 23 _l24 (_J 23 _l19 _l20)) (_J 12 (_J 23 _l0 (_J 23 _l12 (_V 20 _hw))) (_J 23 _l25 (_J 23 _l21 _l22)))) (_J 12 (_J 23 _l24 (_J 23 _l19 _l20)) (_J 12 (_J 23 _l0 (_J 23 _l12 (_V 20 (_x2 _hw 137 0x5 33 0x2000000d)))) (_J 23 _l25 (_J 23 _l21 _l22))))))) (_J 32 (_J 31 (_J 12 (_J 23 _l1 (_J 23 (_C 7 (-1) (_V 4 0x23e013b0128011e) (_V 15 0x743e043d21330632012c722a202842212020211a02152211120f120ab401)) (_V 22 0x1d4e850e0c0cc30c850c424c028afd0aad0a0249580850c80247da078c068905c244c7444902c900c900805a0281))) (_J 12 (_J 23 _l1 (_J 23 (_V 23 0x273b743a1c3958381c37103304321d30742d0e2c3c28032520211f201d1f101a1d1301110c0a1a070c0374027801) (_V 23 0x273a1c3958381c37103304321d30742d0e2c3c28032520211f201d1f101a80171d1301110c0b1a070c03f4027801))) (_J 23 _l1 (_J 23 (_V 22 (_xL _hi 80 0 0x4e1d64053f0d23040c3f083a0414131d021b4e1170100c0a13070c0358027801)) (_V 22 (_xL _hj 80 0 0x4e1d64053f0d23040c3f083a6c071c160d1f6814aa1170100c0b13070c03bc027801)))))) (_J 31 (_J 12 (_J 23 _l16 (_J 23 (_C 7 (-1) _l2 _l26) (_V 22 _hx))) (_J 12 (_J 23 (_V 22 0x220e404c02b8983518332032773001300ab508ac05202a83e27302101300a746068043c298ac157713ac11600f600a01300a21dc1c0f00281) (_J 23 _l13 _l14)) (_J 23 (_V 17 (_xL _ht 16 0 0x1a3b17010502000b1f021b1e00051f0d6b067801)) (_J 23 _l8 _l7)))) (_J 12 (_J 23 _l16 (_J 23 (_C 7 (-1) _l2 _l26) (_V 22 (_x0 _hx 120 0x33000004000037)))) (_J 12 (_J 23 _l1 (_J 23 _l13 _l14)) (_J 23 (_V 20 (_x0 _ht 72 0x24394c384c371633200b0503481f2f18600b2a082d3a1a0105025f0e00001b)) (_J 23 _l8 _l7)))))) (_J 31 (_J 12 (_J 23 _l11 (_J 23 (_J 38 (_J 46 (_J 16 (_C 7 0 (_V 24 _hy) (_C 3 (-1) (_V 22 _hz) (_V 21 _hA))) _l10) (_J 16 (_C 3 (-1) (_V 22 (_x0 _hz 336 0x1)) (_V 21 (_x0 _hA 320 0x1))) _l10)) (_V 23 0x163d8a399835323419330632192b3228092624233221981d191a2217360e660c120b980832076c0524040202fc01)) (_V 19 0xc4ea20d500d0b0cc30c910adc0a02495608620746070b068705c902e2020dc1c900c500805a0281))) (_J 12 (_J 23 (_V 22 0xc3934351034083304320d30222802251021081f341d081a0518141734150d13040f0c0a34081b0708037801) (_J 23 (_V 22 0xf3b923a01000ae404002b7963514340a32403001000ab4d4b12ca0249d007e5875004c0848783c782a5821501e480804b0281) (_V 22 0x3ce804002b901000ade58d450d028c900c004002ad352c4b280927401f961d9217401302121e0f1e0a9608540701240a0804b0281))) (_J 23 _l11 (_J 23 _l9 (_V 20 (_x0 _hf 87 0xda7402d0cfb4099043218d0b10e1ab417bdb42da86a082801ffa011d020000001ef402003e000eb)))))) (_J 31 (_J 12 (_J 23 _l15 (_J 23 (_C 7 (-1) _l2 (_J 38 (_J 46 (_J 16 (_C 18 0 (_C 7 0 (_V 25 (_x2 _hy 368 0x50427801 177 0xe0105038b0e8d0109020f8707810402881f)) (_V 25 (_x2 _hs 235 0xfa1c0a0c022c0410180e0e1e0220062c3c00001 48 0x504090e1404001f00030001000f))) (_V 26 (_x2 _hs 320 0x84100010e0506011602060d 48 0x5040f03020e14020a051e3e0504090e1404001f00030001000f))) (_V 22 (_x0 _h8 159 0xb3b9706a7053c8da48ea00fa18c19849685a5826d1de29c8785))) (_V 25 (_x0 (_x0 (_x0 _hs 363 0x280028003) 235 0x1) 48 0x504090e1404001f00030001000f))) (_V 27 0x4a02be8a3d6e3998354a344b3312324a2f972b4e281b266c23962101300a752c693861985d2851304688380830d82c04c028801440a15b01018080bd0281))) (_V 22 0x29ce940e2e0d6b0d210cc90c940c780ac05902a81b2501080a8405c029d841ab81854175c116c0b01700a22441db00cf00810e0281))) (_J 12 (_J 23 _l15 (_J 23 (_V 20 0x123b283a02393c38023702320b303e2d012c1e280b20091e051c0b180b130611060f060a28023c01) (_V 20 (_x0 _he 64 0xc000c000c0004001c001c00070005000d003e03030c001e0e000200010d01)))) (_J 23 (_V 21 _hB) (_J 23 _l9 (_V 20 (_x0 _hf 87 0xda7402d0cfb4099043218d0b10e1ab417bdb42da86a082801f9703108805a8b116c006003e000eb)))))) (_C 18 0 (_V 3 0x2370136011f) (_J 12 (_J 23 (_V 21 _hC) (_J 23 (_C 7 (-1) (_V 7 0x43f023c01300228011801130107) (_J 38 (_V 26 (_x2 _hs 320 0x103f1a03100510021c0d060d 48 0x5040f03020e14020a051e3e0504090e1404001f00030001000f)) (_V 24 0x1c3c623994376435193306323e314b2b6428092624233221341d191a641822173211360e120b34086c0524040202fc01))) (_V 22 (_x0 (_x0 (_xL _hB 16 391 0x10007) 108 0x4c0000000001) 0 0xe0e838f0281)))) (_J 12 (_J 23 (_V 19 0x483a58372c35023308323b30ec2a782804212a20021a671854173b132e11180f180a1107f001) (_J 23 (_V 20 0x123c283b023a3c39023802320b303e2d012c1e280b20091e051c0b180b130611060f060a28023c01) (_V 20 (_x0 _he 64 0xd000f000d000b001c001c00070005000d003e03030c001e0e000200010d01)))) (_J 23 (_V 21 (_x0 _hC 332 0x1)) (_J 23 (_V 20 (_x0 _hu 284 0x7000100000004000000f)) (_V 20 0x6d3b01680ae405a02b80c325a3001680ab6d0a004950081007e686004302975a134011200f240b1907040301f40a0805a0281))))))))))
   51
   ⟨⟨⟨⟨⟨⟨(hDeq).le, (hDeq).ge⟩, ⟨hH, (hSeq).le⟩⟩, ⟨⟨(hSeq).ge, (hVeq).le⟩, ⟨(hVeq).ge, ha⟩⟩⟩, ⟨⟨⟨(hcf).le, (hcf).ge⟩, ⟨hchg, hchgLo⟩⟩, ⟨⟨(hcr).imp (fun _x => ⟨⟨((_x).1).le, ((_x).1).ge⟩, (_x).2⟩) (fun _x => (_x).imp (fun _x => ⟨⟨((_x).1).le, ((_x).1).ge⟩, (_x).2⟩) (fun _x => ⟨⟨((_x).1).le, ((_x).1).ge⟩, (_x).2⟩)), (hdeq).le⟩, ⟨(hdeq).ge, hdl⟩⟩⟩⟩, ⟨⟨⟨⟨(hep).imp (fun _x => ⟨(_x).le, (_x).ge⟩) (fun _x => ⟨(_x).le, (_x).ge⟩), hep0⟩, ⟨hep1, (hff).le⟩⟩, ⟨⟨(hff).ge, hg⟩, ⟨hg1_0, (hg1c).imp (fun _x => ⟨⟨((_x).1).le, ((_x).1).ge⟩, ⟨((_x).2).le, ((_x).2).ge⟩⟩) (fun _x => (_x).imp (fun _x => ⟨⟨((_x).1).le, ((_x).1).ge⟩, ⟨⟨(((_x).2).1).le, (((_x).2).1).ge⟩, ⟨(((_x).2).2).le, (((_x).2).2).ge⟩⟩⟩) (fun _x => ⟨(_x).1, ⟨⟨(((_x).2).1).le, (((_x).2).1).ge⟩, ⟨(((_x).2).2).le, (((_x).2).2).ge⟩⟩⟩))⟩⟩⟩, ⟨⟨⟨hh, (hloss).le⟩, ⟨(hloss).ge, hm⟩⟩, ⟨⟨hmcap, hmp⟩, ⟨ho, ⟨(hpb).imp (fun _x => ⟨(_x).1, ⟨((_x).2).le, ((_x).2).ge⟩⟩) (fun _x => (_x).imp (fun _x => ⟨(_x).1, ⟨((_x).2).le, ((_x).2).ge⟩⟩) (fun _x => ⟨(_x).1, ⟨((_x).2).le, ((_x).2).ge⟩⟩)), (hpe).imp (fun _x => _x) (fun _x => ⟨(_x).le, (_x).ge⟩)⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(hpeq).le, (hpeq).ge⟩, ⟨(hratio).le, (hratio).ge⟩⟩, ⟨⟨hres, hrg⟩, ⟨hsc, (hsf).le⟩⟩⟩, ⟨⟨⟨(hsf).ge, hwp⟩, ⟨(hwr).le, (hwr).ge⟩⟩, ⟨⟨hyd, (hyy).imp (fun _x => ⟨(_x).le, (_x).ge⟩) (fun _x => ⟨(_x).le, (_x).ge⟩)⟩, ⟨hyy0, ⟨hyy1, hzd⟩⟩⟩⟩⟩, ⟨⟨⟨⟨_bad, (le_refl (0 : ℤ))⟩, ⟨(le_refl (0 : ℤ)), (le_refl (0 : ℤ))⟩⟩, ⟨⟨(le_refl (0 : ℤ)), (le_refl (0 : ℤ))⟩, ⟨(le_refl (0 : ℤ)), (le_refl (0 : ℤ))⟩⟩⟩, ⟨⟨⟨(le_refl (0 : ℤ)), (le_refl (0 : ℤ))⟩, ⟨(le_refl (0 : ℤ)), (le_refl (0 : ℤ))⟩⟩, ⟨⟨(le_refl (0 : ℤ)), (le_refl (0 : ℤ))⟩, ⟨(le_refl (0 : ℤ)), ⟨(le_refl (0 : ℤ)), (le_refl (0 : ℤ))⟩⟩⟩⟩⟩⟩⟩
   (by decide +kernel)
private theorem uCV0
  (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb:ℤ)
  (ha:a=1) (hh:2≤h) (ho:0≤o) (hg:0≤g) (hg1_0:0≤g1)
  (hyd:0≤yd) (hzd:0≤zd) (hP:0≤P) (hwp:0≤wp) (hm:0≤m) (hmcap:m≤2*th)
  (hyy:yy=0∨yy=1) (hff:a+h=2*o+yy) (hsf:o=2*e2+zz) (hwr:th=o+2*g)
  (hep:2*ep-m=0∨2*ep-m=1) (hdl:2*ep≤k)
  (hsc:(2*m≤th∧loss≤0)∨(th≤2*m∧loss≤2*m-th))
  (hpe:(ep≤th-m∧ep≤a+2*R)∨th-m-a=2*R)
  (hmp:g-R-pb≤P)
  (hpb:(th-ep-h≤0∧pb=0)∨(0≤th-ep-h∧2*pb-(th-ep-h)=0)∨(0≤th-ep-h∧2*pb-(th-ep-h)=1))
  (hcf:P=e2+2*wp)
  (hcr:(wp=g+zd∧g+zd≤g1+yd)∨(wp=g1+yd∧g1+yd≤g+zd)∨(g+zd=g1+yd∧g+zd≤wp))
  (hpeq:fw=wp+(R-g1)) (hdeq:k=2*kr)
  (hloss:loss = -(o+2*fw)) (hDeq:x=e2+wp) (hVeq:Vv=kr-2*x)
  (hSeq:sc=k+R-g1)
  (hres:18≤a+zz+4*sc)
  (chg H az:ℤ) (hH:16≤H) (hchg:0≤chg) (hchgLo:g1-H≤chg)
  (hratio:4*az=zd+4*x+3*Vv-sc-zz)
  (hg1c:(g1=0∧zz=0)∨(g1=H∧zd=0∧zz=1)∨(2*H≤g1∧zd=0∧zz=1))
  (hrg:16*az≤5*H∨6*H≤16*az):
  11*(g1-R)≤3*k+30*x+6*zz+3*chg+(-13):=by
 suffices hgoal:11*(g1-R)-(3*k+30*x+6*zz+3*chg) ≤ -13 by linarith only[hgoal]
 have hyy0:0≤yy:=by rcases hyy with h | h<;>omega
 have hyy1:yy≤1:=by rcases hyy with h | h<;>omega
 have hep0:0≤2*ep-m:=by rcases hep with h | h<;>omega
 have hep1:2*ep-m≤1:=by rcases hep with h | h<;>omega
 by_contra! _bad
 let _l0 := _V 15 _hD
 let _l1 := _V 17 (_x0 (_xL _hD 32 256 0x3) 0 0x1a051a181f041f0b74020c027801)
 let _l2 := _V 21 0xcf42b703700ad806e02b401b80ac360bd30b811e02addc2901b40a981096c092448c0b002a201b00a7f6064108028ee40b01270a20210028605040a0c0da0281
 let _l3 := _V 23 0x30cdc07602b6203502580ad008e02b34030102f142e962c02580aac40a804b02a60f23201f10199617961320113c0b47083c0301d80a080960281
 let _l4 := _V 20 _hE
 let _l5 := _V 20 (_x2 _hE 140 0x402d00022bb424ffb8eed990413d8e1fc6895ac3ba117994dd8ee418d81 49 0x3800001d)
 let _l6 := _V 23 0x3637ca34192f062ea62d65297e2609242421321f1a1e981d1919981722164c11360f120c1a076c0524040202fc01
 let _l7 := _V 20 _hF
 let _l8 := _V 20 0x1d4d804402b42c2f0c2e01100ab620a6d098248d607c107ae074b066e05c705970449030341c900c500805a0281
 let _l9 := _V 22 _hG
 let _l10 := _V 20 (_x0 _hF 294 0x483764ec11e3ca02d)
 let _l11 := _V 20 _hH
 let _l12 := _V 20 (_x0 _hH 264 0x4836fce934ec11e3ca02d)
 let _l13 := _V 20 0x24375036043578340433042e1f2c7c2b022a3c26161e141d33171f1316110c100c0b090850027801
 let _l14 := _V 20 0x2436043578340433042e1f2c7c2b022a3c26161e141d33175c161f1316110c100c0c0908ac027801
 let _l15 := _V 19 0x24374c364c34162f042e132c4c2b3c262c1f0c1a1619131713130c110c100c0b13084c027801
 let _l16 := _V 19 0x2737583658345833102f042e162c582b3c260323201f1019161716130c0b13080c0358027801
 let _l17 := _V 19 0x273658345833102f042e162c582b3c260323201f10191617641616130c0c13080c03bc027801
 let _l18 := _V 18 0x168d708d008c0d4bc28bb08b584a65899a87e5874d466585c1059a8447840782c081c04b0281
 let _l19 := _V 19 0x27350c30042f042e1c2c70283c260323081f041d0419201718161c1308110c0b0d080c037801
 let _l20 := _V 19 0x123578311c30082e172c0e293c260e250623781b171740165c151713180b78092d081803f001
 let _l21 := _V 19 0x24374c3678347833042e1e2c782b3c26161e161d011a34171e1317110c100c0b08084c027801
 let _l22 := _V 19 0x243678347833042e1e2c782b3c26161e161d011a341758161e1317110c100c0c0808a4027801
 let _l23 := _V 18 0x6cd568c4a8c030b968a56898b094248c0876d06d705d8058b844902ed0248420900c05a0281
 let _l24 := _V 18 _hI
 let _l25 := _V 18 (_x0 _hI 256 0x20007)
 let _l26 := _V 18 (_x0 _h4 32 0x100030000000300010001001f0001000f)
 let _l27 := _V 18 (_x0 _h5 32 0x1000300000003000100030001001f0007000f)
 let _l28 := _V 18 (_x0 _hI 75 0x5c06580e00002c001)
 let _l29 := _V 18 (_xL _h2 32 0 0x70d0c0839050307071605270c1b070019131a54123a0d06023c01)
 let _l30 := _V 18 0x363576341f2f062e762d3b295a263e1f021e5c1d1f195c17041640111210120b0207b401
 let _l31 := _V 17 0x2735042e222c082a78283c2608250323101e22172016101522130c0b0f080c037801
 let _l32 := _V 17 _hJ
 let _l33 := _V 17 (_x0 _hJ 240 0x7)
 exact _go 24 (_B 13 (_B 6 (_B 3 (_B 1 (_L H) (_B 2 (_L P) (_L R))) (_B 4 (_L Vv) (_B 5 (_L a) (_L az)))) (_B 9 (_B 7 (_L chg) (_B 8 (_L e2) (_L ep))) (_B 11 (_B 10 (_L fw) (_L g)) (_B 12 (_L g1) (_L h))))) (_B 20 (_B 16 (_B 14 (_L k) (_B 15 (_L kr) (_L loss))) (_B 18 (_B 17 (_L m) (_L o)) (_B 19 (_L pb) (_L sc)))) (_B 23 (_B 21 (_L th) (_B 22 (_L wp) (_L x))) (_B 25 (_B 24 (_L yd) (_L yy)) (_B 26 (_L zd) (_L zz))))))
   (_B 29 (_B 14 (_B 7 (_B 3 (_B 1 (_L (_le (_v 22) (_a (_v 7) (_v 21)))) (_B 2 (_L (_le (_a (_v 7) (_v 21)) (_v 22))) (_L (_le (_n 16) (_v 0))))) (_B 5 (_B 4 (_L (_le (_v 19) (_s (_a (_v 13) (_v 2)) (_v 11)))) (_L (_le (_s (_a (_v 13) (_v 2)) (_v 11)) (_v 19)))) (_B 6 (_L (_le (_v 3) (_s (_v 14) (_m 2 (_v 22))))) (_L (_le (_s (_v 14) (_m 2 (_v 22))) (_v 3)))))) (_B 10 (_B 8 (_L (_le (_v 4) (_n 1))) (_B 9 (_L (_le (_n 1) (_v 4))) (_L (_le (_v 1) (_a (_v 7) (_m 2 (_v 21))))))) (_B 12 (_B 11 (_L (_le (_a (_v 7) (_m 2 (_v 21))) (_v 1))) (_L (_p (_v 6)))) (_B 13 (_L (_le (_s (_v 11) (_v 0)) (_v 6))) (_L (_al (_bo (_bo (_le (_v 21) (_a (_v 10) (_v 25))) (_le (_a (_v 10) (_v 25)) (_v 21))) (_le (_a (_v 10) (_v 25)) (_a (_v 11) (_v 23)))) (_al (_bo (_bo (_le (_v 21) (_a (_v 11) (_v 23))) (_le (_a (_v 11) (_v 23)) (_v 21))) (_le (_a (_v 11) (_v 23)) (_a (_v 10) (_v 25)))) (_bo (_bo (_le (_a (_v 10) (_v 25)) (_a (_v 11) (_v 23))) (_le (_a (_v 11) (_v 23)) (_a (_v 10) (_v 25)))) (_le (_a (_v 10) (_v 25)) (_v 21)))))))))) (_B 21 (_B 17 (_B 15 (_L (_le (_v 13) (_m 2 (_v 14)))) (_B 16 (_L (_le (_m 2 (_v 14)) (_v 13))) (_L (_le (_m 2 (_v 8)) (_v 13))))) (_B 19 (_B 18 (_L (_p (_s (_m 2 (_v 8)) (_v 16)))) (_L (_le (_s (_m 2 (_v 8)) (_v 16)) (_n 1)))) (_B 20 (_L (_le (_a (_v 4) (_v 12)) (_a (_m 2 (_v 17)) (_v 24)))) (_L (_le (_a (_m 2 (_v 17)) (_v 24)) (_a (_v 4) (_v 12))))))) (_B 25 (_B 23 (_B 22 (_L (_p (_v 10))) (_L (_al (_bo (_bo (_le (_v 11) (_n 0)) (_le (_n 0) (_v 11))) (_bo (_le (_v 26) (_n 0)) (_le (_n 0) (_v 26)))) (_al (_bo (_bo (_le (_v 11) (_v 0)) (_le (_v 0) (_v 11))) (_bo (_bo (_le (_v 25) (_n 0)) (_le (_n 0) (_v 25))) (_bo (_le (_v 26) (_n 1)) (_le (_n 1) (_v 26))))) (_bo (_le (_m 2 (_v 0)) (_v 11)) (_bo (_bo (_le (_v 25) (_n 0)) (_le (_n 0) (_v 25))) (_bo (_le (_v 26) (_n 1)) (_le (_n 1) (_v 26))))))))) (_B 24 (_L (_le (_n 2) (_v 12))) (_L (_le (_v 15) (_g (_a (_v 17) (_m 2 (_v 9)))))))) (_B 27 (_B 26 (_L (_le (_g (_a (_v 17) (_m 2 (_v 9)))) (_v 15))) (_L (_p (_v 16)))) (_B 28 (_L (_le (_s (_s (_v 10) (_v 2)) (_v 18)) (_v 1))) (_L (_p (_v 17)))))))) (_B 43 (_B 36 (_B 32 (_B 30 (_L (_al (_bo (_le (_s (_s (_v 20) (_v 8)) (_v 12)) (_n 0)) (_bo (_le (_v 18) (_n 0)) (_le (_n 0) (_v 18)))) (_al (_bo (_p (_s (_s (_v 20) (_v 8)) (_v 12))) (_bo (_le (_s (_m 2 (_v 18)) (_s (_s (_v 20) (_v 8)) (_v 12))) (_n 0)) (_le (_n 0) (_s (_m 2 (_v 18)) (_s (_s (_v 20) (_v 8)) (_v 12)))))) (_bo (_p (_s (_s (_v 20) (_v 8)) (_v 12))) (_bo (_le (_s (_m 2 (_v 18)) (_s (_s (_v 20) (_v 8)) (_v 12))) (_n 1)) (_le (_n 1) (_s (_m 2 (_v 18)) (_s (_s (_v 20) (_v 8)) (_v 12))))))))) (_B 31 (_L (_al (_bo (_le (_v 8) (_s (_v 20) (_v 16))) (_le (_v 8) (_a (_v 4) (_m 2 (_v 2))))) (_bo (_le (_s (_s (_v 20) (_v 16)) (_v 4)) (_m 2 (_v 2))) (_le (_m 2 (_v 2)) (_s (_s (_v 20) (_v 16)) (_v 4)))))) (_L (_le (_v 9) (_a (_v 21) (_s (_v 2) (_v 11))))))) (_B 34 (_B 33 (_L (_le (_a (_v 21) (_s (_v 2) (_v 11))) (_v 9))) (_L (_le (_m 4 (_v 5)) (_s (_s (_a (_a (_v 25) (_m 4 (_v 22))) (_m 3 (_v 3))) (_v 19)) (_v 26))))) (_B 35 (_L (_le (_s (_s (_a (_a (_v 25) (_m 4 (_v 22))) (_m 3 (_v 3))) (_v 19)) (_v 26)) (_m 4 (_v 5)))) (_L (_le (_n 18) (_a (_a (_v 4) (_v 26)) (_m 4 (_v 19)))))))) (_B 39 (_B 37 (_L (_al (_le (_m 16 (_v 5)) (_m 5 (_v 0))) (_le (_m 6 (_v 0)) (_m 16 (_v 5))))) (_B 38 (_L (_al (_bo (_le (_m 2 (_v 16)) (_v 20)) (_le (_v 15) (_n 0))) (_bo (_le (_v 20) (_m 2 (_v 16))) (_le (_v 15) (_s (_m 2 (_v 16)) (_v 20)))))) (_L (_le (_v 17) (_a (_m 2 (_v 7)) (_v 26)))))) (_B 41 (_B 40 (_L (_le (_a (_m 2 (_v 7)) (_v 26)) (_v 17))) (_L (_p (_v 21)))) (_B 42 (_L (_le (_v 20) (_a (_v 17) (_m 2 (_v 10))))) (_L (_le (_a (_v 17) (_m 2 (_v 10))) (_v 20))))))) (_B 50 (_B 46 (_B 44 (_L (_p (_v 23))) (_B 45 (_L (_le (_v 24) (_n 1))) (_L (_p (_v 25))))) (_B 48 (_B 47 (_L (_lt (_n (-13)) (_s (_m 11 (_s (_v 11) (_v 2))) (_a (_a (_a (_m 3 (_v 13)) (_m 30 (_v 22))) (_m 6 (_v 26))) (_m 3 (_v 6)))))) (_L (_p (_n 0)))) (_B 49 (_L (_p (_n 0))) (_L (_p (_n 0)))))) (_B 54 (_B 52 (_B 51 (_L (_p (_n 0))) (_L (_p (_n 0)))) (_B 53 (_L (_p (_n 0))) (_L (_p (_n 0))))) (_B 56 (_B 55 (_L (_p (_n 0))) (_L (_p (_n 0)))) (_B 57 (_L (_p (_n 0))) (_L (_p (_n 0)))))))))
   (_J 37 (_J 30 (_J 29 (_J 13 (_J 22 _l0 (_J 22 (_V 15 (_x0 _hD 225 0x1)) _l1)) (_J 13 (_J 22 _l0 (_J 22 (_V 21 _hK) (_V 21 _hL))) (_J 22 _l0 (_J 22 (_V 23 (_x2 _hK 108 0x273784360b0220021406681b481d311c80052706f80d25091c39083d2a0321041 29 0x1)) (_V 23 0x9cd8b0d610d160cc40bc10b884b210ac58a8f0980c8c807c2c78847440664058844c2c4830307820300c04502827801))))) (_J 29 (_J 13 (_J 22 (_V 16 0x27351030042e1e2c78283c260323081a1e1720161e1308110c0b0b080c037801) (_J 22 _l24 _l1)) (_J 13 (_J 22 _l0 (_J 22 _l15 (_V 19 0x24364c34162f042e132c4c2b3c262c1f0c1a161913174c1613130c110c100c0b130898027801))) (_J 22 _l25 (_J 22 _l16 _l17)))) (_J 13 (_J 22 _l0 (_J 22 _l24 _l1)) (_J 13 (_J 22 _l0 (_J 22 _l15 (_V 17 _hM))) (_J 22 _l25 (_J 22 _l16 _l17)))))) (_J 29 (_J 13 (_J 22 _l31 (_J 22 (_V 20 0x1d4dd60d8b0c170bc30b8b0b2c0a2d098248ee07cb07458697064b04c5848902d3c20900d600805a0281) (_V 20 0x1d4d8b0c170bc30b8b0b2c0a2d098248ee07cb07458697065f058b04c584890313c20900f500805a0281))) (_J 13 (_J 22 _l31 (_J 22 (_V 21 0x30cdc0e802b601e80ad409602b401e80acc50b804402ac04400aafd0a804b02a66c250f23501e01100a74044029388123c0bb1083c0303a00a080960281) (_V 21 0x30cd807a02b502580ad007a02b3142e01100ab011002abf42a012c0a99b0943c8d4078044029d03a00a58044029388123c0bb1083c0307400a080960281))) (_J 22 (_V 19 0x273520342033042e222c202b082a58283c2608250323101e2217101522130c0b0f080c037801) (_J 22 (_V 22 0x1d4dc04202b6b034b0332c305c2f0c2e2c2cb02bb4260923b81f2c1d161a5c192c131612240b4f08240301080a0805a0281) (_V 22 0x1d4dac0d2c0ccb0c170bc30b8b0b2c0aed098248ee07cb0745869706404b02962c131612240c4f08240302340a0805a0281))))) (_J 29 (_J 13 (_J 22 _l32 (_J 22 _l26 _l27)) (_J 13 (_J 22 (_V 19 0x17351031042e0e2c102938282c260323201b081a1e1720160e1308110c0b20090b080c037801) (_J 22 _l12 _l10)) (_J 22 _l33 (_J 22 _l11 _l7)))) (_J 13 (_J 22 _l32 (_J 22 _l26 _l27)) (_J 13 (_J 22 (_V 17 0x75350c2e5a2c01680aa2d0984094248cc0788075e85d8059684c4044902c8420900c05a0281) (_J 22 _l12 _l10)) (_J 22 _l33 (_J 22 _l11 _l7))))))) (_J 30 (_J 29 (_J 13 (_J 22 (_V 20 0x1d4d480d0c0bc30b880b4e8b040a7a0a2d098248d807d0078c064e85ce84c8044902cc420900c05a0281) (_J 22 (_V 20 0x1d4dc80d0c0bc30b880b4e8b040a7a0a2d098248d807d0078c064e85ce84c8044902cc420900c05a0281) (_V 19 0x2436162f042e132c4c283c262c1f161e011a161913170c16131317110c100c0c13080c027801))) (_J 13 (_J 22 (_V 18 0x27351030042e202c042a78283c2604250323201720160815201308110c0b0d080c037801) (_J 22 (_V 20 (_x2 _hd 278 0x120d886c03dadeee5113ca009 46 0x1000300030000000000010003001f0001000f)) (_V 20 _hN))) (_J 22 (_V 22 0x1b80adb0cd408e02b402380acd00c040bc50ba58b008e02ab102a012c0a983c8c807c4066585c8056584c8044f02d1c20f00c0960281) (_J 22 (_V 21 (_x0 _hK 266 0x2f000d)) (_V 21 (_x0 (_x0 (_x0 _hL 296 0x2f000d) 136 0x5) 32 0x1c00000000007)))))) (_J 29 (_J 13 (_J 22 _l18 (_J 22 _l28 _l29)) (_J 13 (_J 22 _l19 (_J 22 _l4 _l5)) (_J 22 (_V 16 0x3635b4332130062eb42d5a295a2635258f1d8f1742166a111210120b2107b401) (_J 22 _l3 _l9)))) (_J 13 (_J 22 _l18 (_J 22 _l28 _l29)) (_J 13 (_J 22 _l19 (_J 22 _l4 _l5)) (_J 22 (_V 19 0xc33501c00acc10c130bc50b807002ade029012c0a983c8e607c04b029d4c19012c0a5c205a6044f02c4c1cf00c0960281) (_J 22 _l3 _l9)))))) (_J 29 (_J 13 (_J 22 (_V 17 0x17352031042e162c38282c260323201b16172016201516130c0b200913080c037801) (_J 22 (_J 36 (_V 21 0x1b4ddd0d8e8d0e8c074bc28ba58b474a4e8985c904c8d7088e87c74662838782c9c200450286a80301027401) (_V 23 0x16398a3598313230192f062e1929322609242421321f981b19192216360f660d120c980932086c0524040202fc01)) (_V 20 0x64d980d6e0c560c0b0bc30b8b0a56098248d607ee06cb064705980349032e0253c20900c500805a0281))) (_J 13 (_J 22 _l20 (_J 22 (_V 22 0x1537a036d4352434d43366310730082e3e2cf82b372a45263e1d661b3e1307121810180b66094508a002f001) (_V 22 0x54db50d490d350cd98c41cc020b8f8b3e0acdca91498f875986e8058f84c1c486040602d982514200500282f001))) (_J 22 _l20 (_J 22 (_V 22 0x1a3750362c357c3450331431042e1f2c7c2b0c2a32260c1e141b1f171f130c110c100c0b1409130850027801) (_V 22 0x1a362c357c3450331431042e1f2c7c2b0c2a32260c1e141b1f175c161f130c110c100c0c14091308ac027801))))) (_J 29 (_J 13 (_J 22 _l30 (_J 22 (_J 36 _l2 _l6) _l8)) (_J 13 (_J 22 _l23 (_J 22 _l13 _l14)) (_J 22 (_V 17 0x1d4d405a02b30c2e01680ab6d0a6d098b094248cc078044029d01100a5d805a2044902ce41c900c05a0281) (_J 22 _l21 _l22)))) (_J 13 (_J 22 _l30 (_J 22 (_J 36 _l2 _l6) _l8)) (_J 13 (_J 22 _l23 (_J 22 _l13 _l14)) (_J 22 (_V 16 0x3635b433062eb42d5a295a261f25211e9a1d9a1742165f111210120b2107b401) (_J 22 _l21 _l22))))))))
   47
   ⟨⟨⟨⟨⟨(hDeq).le, ⟨(hDeq).ge, hH⟩⟩, ⟨⟨(hSeq).le, (hSeq).ge⟩, ⟨(hVeq).le, (hVeq).ge⟩⟩⟩, ⟨⟨(ha).le, ⟨(ha).ge, (hcf).le⟩⟩, ⟨⟨(hcf).ge, hchg⟩, ⟨hchgLo, (hcr).imp (fun _x => ⟨⟨((_x).1).le, ((_x).1).ge⟩, (_x).2⟩) (fun _x => (_x).imp (fun _x => ⟨⟨((_x).1).le, ((_x).1).ge⟩, (_x).2⟩) (fun _x => ⟨⟨((_x).1).le, ((_x).1).ge⟩, (_x).2⟩))⟩⟩⟩⟩, ⟨⟨⟨(hdeq).le, ⟨(hdeq).ge, hdl⟩⟩, ⟨⟨hep0, hep1⟩, ⟨(hff).le, (hff).ge⟩⟩⟩, ⟨⟨⟨hg, (hg1c).imp (fun _x => ⟨⟨((_x).1).le, ((_x).1).ge⟩, ⟨((_x).2).le, ((_x).2).ge⟩⟩) (fun _x => (_x).imp (fun _x => ⟨⟨((_x).1).le, ((_x).1).ge⟩, ⟨⟨(((_x).2).1).le, (((_x).2).1).ge⟩, ⟨(((_x).2).2).le, (((_x).2).2).ge⟩⟩⟩) (fun _x => ⟨(_x).1, ⟨⟨(((_x).2).1).le, (((_x).2).1).ge⟩, ⟨(((_x).2).2).le, (((_x).2).2).ge⟩⟩⟩))⟩, ⟨hh, (hloss).le⟩⟩, ⟨⟨(hloss).ge, hm⟩, ⟨hmp, ho⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(hpb).imp (fun _x => ⟨(_x).1, ⟨((_x).2).le, ((_x).2).ge⟩⟩) (fun _x => (_x).imp (fun _x => ⟨(_x).1, ⟨((_x).2).le, ((_x).2).ge⟩⟩) (fun _x => ⟨(_x).1, ⟨((_x).2).le, ((_x).2).ge⟩⟩)), ⟨(hpe).imp (fun _x => _x) (fun _x => ⟨(_x).le, (_x).ge⟩), (hpeq).le⟩⟩, ⟨⟨(hpeq).ge, (hratio).le⟩, ⟨(hratio).ge, hres⟩⟩⟩, ⟨⟨hrg, ⟨hsc, (hsf).le⟩⟩, ⟨⟨(hsf).ge, hwp⟩, ⟨(hwr).le, (hwr).ge⟩⟩⟩⟩, ⟨⟨⟨hyd, ⟨hyy1, hzd⟩⟩, ⟨⟨_bad, (le_refl (0 : ℤ))⟩, ⟨(le_refl (0 : ℤ)), (le_refl (0 : ℤ))⟩⟩⟩, ⟨⟨⟨(le_refl (0 : ℤ)), (le_refl (0 : ℤ))⟩, ⟨(le_refl (0 : ℤ)), (le_refl (0 : ℤ))⟩⟩, ⟨⟨(le_refl (0 : ℤ)), (le_refl (0 : ℤ))⟩, ⟨(le_refl (0 : ℤ)), (le_refl (0 : ℤ))⟩⟩⟩⟩⟩⟩
   (by decide +kernel)
private theorem uCVz
  (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb:ℤ)
  (ha:0≤a) (hh:(-1)≤h) (ho:(-1)≤o) (hg:0≤g) (hg1_0:0≤g1)
  (hyd:0≤yd) (hzd:0≤zd) (hP:0≤P) (hwp:0≤wp) (hm:0≤m) (hmcap:m≤2*th)
  (hyy:yy=0∨yy=1) (hff:a+h=2*o+yy) (hsf:o=2*e2+zz) (hwr:th=o+2*g)
  (hep:2*ep-m=0∨2*ep-m=1) (hdl:2*ep-2≤k)
  (hsc:(2*m≤th∧loss≤2)∨(th≤2*m∧loss≤2*m-th+2))
  (hpe:(ep≤th-m∧ep-1≤a+2*R)∨th-m-1-a=2*R)
  (hmp:g-1-R-pb≤P)
  (hpb:(th-ep-h-1≤0∧pb=0)∨(0≤th-ep-h-1∧2*pb-(th-ep-h-1)=0)∨(0≤th-ep-h-1∧2*pb-(th-ep-h-1)=1))
  (hcf:P=e2+2*wp)
  (hcr:(wp=g+zd∧g+zd≤g1+yd)∨(wp=g1+yd∧g1+yd≤g+zd)∨(g+zd=g1+yd∧g+zd≤wp))
  (hpeq:fw=wp+(R-g1)) (hdeq:k=2*kr)
  (hloss:loss = -(o+2*fw)) (hDeq:x=e2+wp) (hVeq:Vv=kr-2*x)
  (hSeq:sc=k+R-g1)
  (hres: -10≤a+zz+4*sc)
  (chg H az:ℤ) (hH:16≤H) (hchg:0≤chg) (hchgLo:g1-H≤chg)
  (hratio:4*az=zd+4*x+3*Vv-sc-zz)
  (hg1c:(g1=0∧zz=0)∨(g1=H∧zd=0∧zz=1)∨(2*H≤g1∧zd=0∧zz=1))
  (hrg:16*az≤5*H∨6*H≤16*az):
  11*(g1-R)≤3*k+30*x+6*zz+3*chg+(28):=by
 suffices hgoal:11*(g1-R)-(3*k+30*x+6*zz+3*chg)≤28 by linarith only[hgoal]
 have hyy0:0≤yy:=by rcases hyy with h | h<;>omega
 have hyy1:yy≤1:=by rcases hyy with h | h<;>omega
 have hep0:0≤2*ep-m:=by rcases hep with h | h<;>omega
 have hep1:2*ep-m≤1:=by rcases hep with h | h<;>omega
 by_contra! _bad
 let _l0 := _V 19 _hO
 let _l1 := _V 18 (_x0 _hO 104 0x6372a041203001e120508031a3700001a070d03000000001d)
 let _l2 := _V 21 0x1b4e5d0e0e8d8e8c874c428c258bc74ace8a05c984c957090e884746a2838782c9c200450287a80401027401
 let _l3 := _V 19 _hP
 let _l4 := _V 19 (_x2 _hP 281 0x9 88 0x1402170100001600000000001b)
 let _l5 := _V 19 (_x0 _hO 104 0x123f000020071303000000001d)
 let _l6 := _V 18 _hQ
 let _l7 := _V 18 _hR
 let _l8 := _V 17 _hS
 let _l9 := _V 16 0x1139103104300b2e262803252021101a0b180b130c0b2c0908080c042c037801
 let _l10 := _V 16 _hT
 let _l11 := _V 20 0x2739583610310430582f032e262b3c28032520213620311b101a03180c1503131b110c0b0c047801
 let _l12 := _V 20 _hU
 let _l13 := _V 19 _hV
 let _l14 := _V 18 (_x2 _hV 183 0x101b9e0315011d0fb20c0f07a704159e93 102 0x13)
 let _l15 := _V 17 0x123826360b310230262f132b1e2816211e201d1b0b1a061715110610060c06023c01
 let _l16 := _V 15 (_x0 (_xR _hS 32 224 0xf) 0 0x60001001b740d)
 exact _go 24 (_B 13 (_B 6 (_B 3 (_B 1 (_L H) (_B 2 (_L P) (_L R))) (_B 4 (_L Vv) (_B 5 (_L a) (_L az)))) (_B 9 (_B 7 (_L chg) (_B 8 (_L e2) (_L ep))) (_B 11 (_B 10 (_L fw) (_L g)) (_B 12 (_L g1) (_L h))))) (_B 20 (_B 16 (_B 14 (_L k) (_B 15 (_L kr) (_L loss))) (_B 18 (_B 17 (_L m) (_L o)) (_B 19 (_L pb) (_L sc)))) (_B 23 (_B 21 (_L th) (_B 22 (_L wp) (_L x))) (_B 25 (_B 24 (_L yd) (_L yy)) (_B 26 (_L zd) (_L zz))))))
   (_B 30 (_B 15 (_B 7 (_B 3 (_B 1 (_L (_le (_v 22) (_a (_v 7) (_v 21)))) (_B 2 (_L (_le (_a (_v 7) (_v 21)) (_v 22))) (_L (_le (_n 16) (_v 0))))) (_B 5 (_B 4 (_L (_p (_v 1))) (_L (_le (_v 19) (_s (_a (_v 13) (_v 2)) (_v 11))))) (_B 6 (_L (_le (_s (_a (_v 13) (_v 2)) (_v 11)) (_v 19))) (_L (_le (_v 3) (_s (_v 14) (_m 2 (_v 22)))))))) (_B 11 (_B 9 (_B 8 (_L (_le (_s (_v 14) (_m 2 (_v 22))) (_v 3))) (_L (_p (_v 4)))) (_B 10 (_L (_le (_v 1) (_a (_v 7) (_m 2 (_v 21))))) (_L (_le (_a (_v 7) (_m 2 (_v 21))) (_v 1))))) (_B 13 (_B 12 (_L (_p (_v 6))) (_L (_le (_s (_v 11) (_v 0)) (_v 6)))) (_B 14 (_L (_al (_bo (_bo (_le (_v 21) (_a (_v 10) (_v 25))) (_le (_a (_v 10) (_v 25)) (_v 21))) (_le (_a (_v 10) (_v 25)) (_a (_v 11) (_v 23)))) (_al (_bo (_bo (_le (_v 21) (_a (_v 11) (_v 23))) (_le (_a (_v 11) (_v 23)) (_v 21))) (_le (_a (_v 11) (_v 23)) (_a (_v 10) (_v 25)))) (_bo (_bo (_le (_a (_v 10) (_v 25)) (_a (_v 11) (_v 23))) (_le (_a (_v 11) (_v 23)) (_a (_v 10) (_v 25)))) (_le (_a (_v 10) (_v 25)) (_v 21)))))) (_L (_le (_v 13) (_m 2 (_v 14)))))))) (_B 22 (_B 18 (_B 16 (_L (_le (_m 2 (_v 14)) (_v 13))) (_B 17 (_L (_le (_s (_m 2 (_v 8)) (_n 2)) (_v 13))) (_L (_p (_s (_m 2 (_v 8)) (_v 16)))))) (_B 20 (_B 19 (_L (_le (_s (_m 2 (_v 8)) (_v 16)) (_n 1))) (_L (_le (_a (_v 4) (_v 12)) (_a (_m 2 (_v 17)) (_v 24))))) (_B 21 (_L (_le (_a (_m 2 (_v 17)) (_v 24)) (_a (_v 4) (_v 12)))) (_L (_p (_v 10)))))) (_B 26 (_B 24 (_B 23 (_L (_p (_v 11))) (_L (_al (_bo (_bo (_le (_v 11) (_n 0)) (_le (_n 0) (_v 11))) (_bo (_le (_v 26) (_n 0)) (_le (_n 0) (_v 26)))) (_al (_bo (_bo (_le (_v 11) (_v 0)) (_le (_v 0) (_v 11))) (_bo (_bo (_le (_v 25) (_n 0)) (_le (_n 0) (_v 25))) (_bo (_le (_v 26) (_n 1)) (_le (_n 1) (_v 26))))) (_bo (_le (_m 2 (_v 0)) (_v 11)) (_bo (_bo (_le (_v 25) (_n 0)) (_le (_n 0) (_v 25))) (_bo (_le (_v 26) (_n 1)) (_le (_n 1) (_v 26))))))))) (_B 25 (_L (_le (_n (-1)) (_v 12))) (_L (_le (_v 15) (_g (_a (_v 17) (_m 2 (_v 9)))))))) (_B 28 (_B 27 (_L (_le (_g (_a (_v 17) (_m 2 (_v 9)))) (_v 15))) (_L (_p (_v 16)))) (_B 29 (_L (_le (_v 16) (_m 2 (_v 20)))) (_L (_le (_s (_s (_s (_v 10) (_n 1)) (_v 2)) (_v 18)) (_v 1)))))))) (_B 45 (_B 37 (_B 33 (_B 31 (_L (_le (_n (-1)) (_v 17))) (_B 32 (_L (_al (_bo (_le (_s (_s (_s (_v 20) (_v 8)) (_v 12)) (_n 1)) (_n 0)) (_bo (_le (_v 18) (_n 0)) (_le (_n 0) (_v 18)))) (_al (_bo (_p (_s (_s (_s (_v 20) (_v 8)) (_v 12)) (_n 1))) (_bo (_le (_s (_m 2 (_v 18)) (_s (_s (_s (_v 20) (_v 8)) (_v 12)) (_n 1))) (_n 0)) (_le (_n 0) (_s (_m 2 (_v 18)) (_s (_s (_s (_v 20) (_v 8)) (_v 12)) (_n 1)))))) (_bo (_p (_s (_s (_s (_v 20) (_v 8)) (_v 12)) (_n 1))) (_bo (_le (_s (_m 2 (_v 18)) (_s (_s (_s (_v 20) (_v 8)) (_v 12)) (_n 1))) (_n 1)) (_le (_n 1) (_s (_m 2 (_v 18)) (_s (_s (_s (_v 20) (_v 8)) (_v 12)) (_n 1))))))))) (_L (_al (_bo (_le (_v 8) (_s (_v 20) (_v 16))) (_le (_s (_v 8) (_n 1)) (_a (_v 4) (_m 2 (_v 2))))) (_bo (_le (_s (_s (_s (_v 20) (_v 16)) (_n 1)) (_v 4)) (_m 2 (_v 2))) (_le (_m 2 (_v 2)) (_s (_s (_s (_v 20) (_v 16)) (_n 1)) (_v 4)))))))) (_B 35 (_B 34 (_L (_le (_v 9) (_a (_v 21) (_s (_v 2) (_v 11))))) (_L (_le (_a (_v 21) (_s (_v 2) (_v 11))) (_v 9)))) (_B 36 (_L (_le (_m 4 (_v 5)) (_s (_s (_a (_a (_v 25) (_m 4 (_v 22))) (_m 3 (_v 3))) (_v 19)) (_v 26)))) (_L (_le (_s (_s (_a (_a (_v 25) (_m 4 (_v 22))) (_m 3 (_v 3))) (_v 19)) (_v 26)) (_m 4 (_v 5))))))) (_B 41 (_B 39 (_B 38 (_L (_le (_n (-10)) (_a (_a (_v 4) (_v 26)) (_m 4 (_v 19))))) (_L (_al (_le (_m 16 (_v 5)) (_m 5 (_v 0))) (_le (_m 6 (_v 0)) (_m 16 (_v 5)))))) (_B 40 (_L (_al (_bo (_le (_m 2 (_v 16)) (_v 20)) (_le (_v 15) (_n 2))) (_bo (_le (_v 20) (_m 2 (_v 16))) (_le (_v 15) (_a (_s (_m 2 (_v 16)) (_v 20)) (_n 2)))))) (_L (_le (_v 17) (_a (_m 2 (_v 7)) (_v 26)))))) (_B 43 (_B 42 (_L (_le (_a (_m 2 (_v 7)) (_v 26)) (_v 17))) (_L (_p (_v 21)))) (_B 44 (_L (_le (_v 20) (_a (_v 17) (_m 2 (_v 10))))) (_L (_le (_a (_v 17) (_m 2 (_v 10))) (_v 20))))))) (_B 52 (_B 48 (_B 46 (_L (_p (_v 23))) (_B 47 (_L (_le (_v 24) (_n 1))) (_L (_p (_v 25))))) (_B 50 (_B 49 (_L (_lt (_n 28) (_s (_m 11 (_s (_v 11) (_v 2))) (_a (_a (_a (_m 3 (_v 13)) (_m 30 (_v 22))) (_m 6 (_v 26))) (_m 3 (_v 6)))))) (_L (_p (_n 0)))) (_B 51 (_L (_p (_n 0))) (_L (_p (_n 0)))))) (_B 56 (_B 54 (_B 53 (_L (_p (_n 0))) (_L (_p (_n 0)))) (_B 55 (_L (_p (_n 0))) (_L (_p (_n 0))))) (_B 58 (_B 57 (_L (_p (_n 0))) (_L (_p (_n 0)))) (_B 59 (_L (_p (_n 0))) (_L (_p (_n 0)))))))))
   (_J 39 (_J 32 (_J 31 (_J 13 (_J 23 _l0 (_J 23 _l9 _l8)) (_J 13 (_J 23 _l0 (_J 23 (_V 22 (_x2 _hN 120 0x120e404510b5c93ae43b4939e73d0a3bd9650165081f929b9887679a6d9c15f8ba30d 32 0x1c00000f9)) (_V 22 (_x2 _hN 120 0x120e1f0df4002a0037017700da47824e9ee63e5d7a83320b7f0642015d0700a80004d 34 0xb)))) (_J 23 _l0 (_J 23 (_V 22 (_x2 _hN 120 0x483901140ae0d0075487ebbad39e73d0a3bd9650165081f929b9887679a6d9c15f8ba30d 32 0x1c00000f9)) (_V 22 (_x2 _hN 120 0x48387c3701152a0130037017700da47824e9ee63e5d7a83320b7f0642015d0700a80004d 34 0xb)))))) (_J 31 (_J 13 (_J 23 _l1 (_J 23 _l9 _l8)) (_J 13 (_J 23 _l1 (_J 23 (_V 18 _hW) (_V 18 _hX))) (_J 23 _l1 (_J 23 (_V 19 (_x0 _hW 240 0x27397f01200e0003)) (_V 19 (_x0 _hX 256 0x27385f0e0003)))))) (_J 13 (_J 23 _l16 (_J 23 _l9 _l8)) (_J 13 (_J 23 _l14 (_J 23 (_V 16 _hY) (_V 17 _hZ))) (_J 23 _l14 (_J 23 (_V 17 (_x0 _hY 208 0x12393401000e0003)) (_V 18 (_x0 _hZ 240 0x24385c0e0003)))))))) (_J 31 (_J 13 (_J 23 _l3 (_J 23 _l6 _l7)) (_J 13 (_J 23 _l3 (_J 23 (_V 20 _h00) (_V 20 (_x2 _h00 143 0x8063001e002000080080006161921f45554c41ce224e4f25cab7c02b41ef4d311 47 0xe00000bd)))) (_J 23 _l3 (_J 23 (_V 20 (_x0 _h00 300 0xd10000001)) (_V 20 (_x2 _h00 143 0x8063001e06a800080000006161921f45554c41ce224e4f25cab7c02b41ef4d311 47 0xe00000bd)))))) (_J 31 (_J 13 (_J 23 _l4 (_J 23 _l6 _l7)) (_J 13 (_J 23 _l4 (_J 23 (_V 19 (_x2 _hQ 96 0x243968016a0e300717023a1f481d1a073f0a3033443b0c033a09 25 0x35)) (_V 19 (_x2 _hR 98 0x90e1a038c01c5c08e87d2074681cfc28c0cd10ec300dc434841 26 0x3f)))) (_J 23 _l4 (_J 23 (_V 18 (_x0 _hQ 240 0x3)) (_V 20 (_x2 _hR 98 0x90e130d9a034c01c5c08e87d2074681cfc28c0cd10ec300dc434841 26 0x3f)))))) (_J 13 (_J 23 _l16 (_J 23 _l6 _l7)) (_J 13 (_J 23 _l13 (_J 23 (_V 20 (_x2 _hv 223 0x100010007000700010001000f 32 0x1f0001000f)) (_V 20 (_x2 _hw 253 0x10007000700010001000f 46 0x1f0007000f)))) (_J 23 _l13 (_J 23 (_V 20 (_x2 _hv 223 0x9071f9ae69bc23a79475a010001000f 32 0x1f0001000f)) (_V 20 (_x2 _hw 253 0x9072c9bc23a79475a010001000f 46 0x1f0007000f))))))))) (_J 32 (_J 31 (_J 13 (_J 23 _l5 (_J 23 (_V 15 0x123926360b310230262f132b1e2816211e201d1b0b1a15110610060b3c01) (_V 17 (_x0 _hS 72 0x113c02070000000001)))) (_J 13 (_J 23 _l5 (_J 23 (_V 22 _h01) (_V 22 _h02))) (_J 23 _l5 (_J 23 (_V 22 (_x0 _h01 296 0x363924df7ad529ee9200b)) (_V 22 (_x0 _h02 340 0x363852d529ee9200b)))))) (_J 31 (_J 13 (_J 23 _l1 (_J 23 _l11 _l15)) (_J 13 (_J 23 _l1 (_J 23 (_V 22 (_x2 _hG 113 0x7bb06bb018002918d138f8d8e3482ba83ad850c1bb11f809c9e06cd87 25 0x3800047)) (_V 22 (_x0 _hG 112 0xe000206027006001e001e000200060006000e003e003e0003000f0001)))) (_J 23 _l1 (_J 23 (_V 22 (_x2 _hG 113 0x7bb06bb018302a98d138f8d8e3482ba83ad850c1bb11f809c9e06cd87 25 0x3800047)) (_V 22 (_x0 _hG 112 0xe000200020006001e001e000200060006000e003e003e0003000f0001)))))) (_J 13 (_J 23 (_V 16 0x123726360b310230262f132b1e28162101201d1f0b1a1d1815110610060b3c01) (_J 23 _l11 _l15)) (_J 13 (_J 23 (_V 19 0xbcdca8c8b8c440c0a8ba3ca17084b87c3478b8696061505ca84d7044c040c02f0827080c0780281) (_J 23 (_V 17 (_x2 _hZ 96 0x1340e6e041202121e6e0344052c36070501034e0f 27 0xfd)) (_V 18 (_x0 _hZ 82 0x90e1a039b81c48092074a8195030a4204404c4140009643d381)))) (_J 23 (_V 16 0x123726350b310230262f132b1e28162101201d1f0b1a1d1815110610060b3c01) (_J 23 (_V 22 0x27395838683668350832083104300b2e682d3c280325102108201e1e081a0b180b1308110c0b0c0458027801) (_V 22 0x2738683668350832083104300b2e682d3c280325102108201e1e081a0b1864170b1308110c0c0c04bc027801))))))) (_J 31 (_J 13 (_J 23 _l0 (_J 23 (_J 38 _l2 (_V 22 _h03)) (_V 19 (_x0 (_xR _hU 16 265 0x3) 0 0x520228010000560f1c062c01001c16050e0bbe03)))) (_J 13 (_J 23 _l0 (_J 23 (_V 20 _h04) (_V 20 (_x2 _h04 96 0x1540f7c017c030005121e6a037e013e042a08003f04010702490b 26 0x1ff)))) (_J 23 _l0 (_J 23 (_V 20 (_x0 _h04 250 0x1001f)) (_V 20 (_x2 _h04 96 0x1540f780100030005121e6a037e013e042a08003f04010702490b 26 0x1ff)))))) (_J 31 (_J 13 (_J 23 _l10 (_J 23 (_J 38 _l2 (_V 24 (_x0 (_xL _h03 32 345 0x17) 0 0x17000000380f14181f1d02067e0a100c6e04d8040202fc01))) _l12)) (_J 13 (_J 23 _l10 (_J 23 (_V 20 _h05) (_V 20 _h06))) (_J 23 _l10 (_J 23 (_V 21 (_x0 _h05 272 0x4839d001740e0003)) (_V 21 (_x0 _h06 302 0x4838a40e0003)))))) (_J 13 (_J 23 (_V 19 (_x0 (_xR _hU 16 288 0xf) 0 0x52022f0100005a000a002d00000000070000be03)) (_J 23 (_J 38 _l2 (_V 24 (_x0 _h03 113 0xe1cb11b03053d839901938f268dad03a106a0059d83b71e031e1683ab021d868803))) _l12)) (_J 13 (_J 23 (_V 21 0x150dcc8cc90c4b0c270b805702a848219c20641d471c241ace18019c0a5d9056704e74461042102c09c0289020c0a0c14a0281) (_J 23 (_V 20 (_x2 _h04 216 0x9 32 0x1c030d060a0f1a020d01001b0503)) (_V 20 _h07))) (_J 23 (_V 19 (_x0 (_xR _hU 16 272 0xf0003) 0 0x52022f0100005a000a002d00000000070000be03)) (_J 23 (_V 20 (_x2 _h04 216 0x4007c00000009 32 0x1c030d060a0f1a020d01001b0503)) (_V 20 (_x0 _h07 266 0x1001f))))))))))
   49
   ⟨⟨⟨⟨⟨(hDeq).le, ⟨(hDeq).ge, hH⟩⟩, ⟨⟨hP, (hSeq).le⟩, ⟨(hSeq).ge, (hVeq).le⟩⟩⟩, ⟨⟨⟨(hVeq).ge, ha⟩, ⟨(hcf).le, (hcf).ge⟩⟩, ⟨⟨hchg, hchgLo⟩, ⟨(hcr).imp (fun _x => ⟨⟨((_x).1).le, ((_x).1).ge⟩, (_x).2⟩) (fun _x => (_x).imp (fun _x => ⟨⟨((_x).1).le, ((_x).1).ge⟩, (_x).2⟩) (fun _x => ⟨⟨((_x).1).le, ((_x).1).ge⟩, (_x).2⟩)), (hdeq).le⟩⟩⟩⟩, ⟨⟨⟨(hdeq).ge, ⟨hdl, hep0⟩⟩, ⟨⟨hep1, (hff).le⟩, ⟨(hff).ge, hg⟩⟩⟩, ⟨⟨⟨hg1_0, (hg1c).imp (fun _x => ⟨⟨((_x).1).le, ((_x).1).ge⟩, ⟨((_x).2).le, ((_x).2).ge⟩⟩) (fun _x => (_x).imp (fun _x => ⟨⟨((_x).1).le, ((_x).1).ge⟩, ⟨⟨(((_x).2).1).le, (((_x).2).1).ge⟩, ⟨(((_x).2).2).le, (((_x).2).2).ge⟩⟩⟩) (fun _x => ⟨(_x).1, ⟨⟨(((_x).2).1).le, (((_x).2).1).ge⟩, ⟨(((_x).2).2).le, (((_x).2).2).ge⟩⟩⟩))⟩, ⟨hh, (hloss).le⟩⟩, ⟨⟨(hloss).ge, hm⟩, ⟨hmcap, hmp⟩⟩⟩⟩⟩, ⟨⟨⟨⟨ho, ⟨(hpb).imp (fun _x => ⟨(_x).1, ⟨((_x).2).le, ((_x).2).ge⟩⟩) (fun _x => (_x).imp (fun _x => ⟨(_x).1, ⟨((_x).2).le, ((_x).2).ge⟩⟩) (fun _x => ⟨(_x).1, ⟨((_x).2).le, ((_x).2).ge⟩⟩)), (hpe).imp (fun _x => _x) (fun _x => ⟨(_x).le, (_x).ge⟩)⟩⟩, ⟨⟨(hpeq).le, (hpeq).ge⟩, ⟨(hratio).le, (hratio).ge⟩⟩⟩, ⟨⟨⟨hres, hrg⟩, ⟨hsc, (hsf).le⟩⟩, ⟨⟨(hsf).ge, hwp⟩, ⟨(hwr).le, (hwr).ge⟩⟩⟩⟩, ⟨⟨⟨hyd, ⟨hyy1, hzd⟩⟩, ⟨⟨_bad, (le_refl (0 : ℤ))⟩, ⟨(le_refl (0 : ℤ)), (le_refl (0 : ℤ))⟩⟩⟩, ⟨⟨⟨(le_refl (0 : ℤ)), (le_refl (0 : ℤ))⟩, ⟨(le_refl (0 : ℤ)), (le_refl (0 : ℤ))⟩⟩, ⟨⟨(le_refl (0 : ℤ)), (le_refl (0 : ℤ))⟩, ⟨(le_refl (0 : ℤ)), (le_refl (0 : ℤ))⟩⟩⟩⟩⟩⟩
   (by decide +kernel)
private theorem uCV1
  (a h o g g1 yd zd P wp m yy zz e2 th k kr loss R fw x Vv sc ep pb:ℤ)
  (ha:0≤a) (hh:(-1)≤h) (ho:(-1)≤o) (hg:0≤g) (hg1_0:0≤g1)
  (hyd:0≤yd) (hzd:0≤zd) (hP:0≤P) (hwp:0≤wp) (hm:0≤m) (hmcap:m≤2*th)
  (hyy:yy=0∨yy=1) (hff:a+h=2*o+yy) (hsf:o=2*e2+zz) (hwr:th=o+2*g)
  (hep:2*ep-m=0∨2*ep-m=1) (hdl:2*ep-2≤k)
  (hsc:(2*m≤th∧loss≤2)∨(th≤2*m∧loss≤2*m-th+2))
  (hpe:(ep≤th-m∧ep-1≤a+2*R)∨th-m-1-a=2*R)
  (hmp:g-1-R-pb≤P)
  (hpb:(th-ep-h-1≤0∧pb=0)∨(0≤th-ep-h-1∧2*pb-(th-ep-h-1)=0)∨(0≤th-ep-h-1∧2*pb-(th-ep-h-1)=1))
  (hcf:P=e2+2*wp)
  (hcr:(wp=g+zd∧g+zd≤g1+yd)∨(wp=g1+yd∧g1+yd≤g+zd)∨(g+zd=g1+yd∧g+zd≤wp))
  (hpeq:fw=wp+(R-g1)) (hdeq:k=2*kr)
  (hloss:loss = -(o+2*fw)) (hDeq:x=e2+wp) (hVeq:Vv=kr-2*x)
  (hSeq:sc=k+R-g1)
  (hres: -11≤a+zz+4*sc)
  (chg H az:ℤ) (hH:16≤H) (hchg:0≤chg) (hchgLo:g1-H≤chg)
  (hratio:4*az=zd+4*x+3*Vv-sc-zz)
  (hg1c:(g1=0∧zz=0)∨(g1=H∧zd=0∧zz=1)∨(2*H≤g1∧zd=0∧zz=1))
  (hrg:16*az≤5*H∨6*H≤16*az):
  11*(g1-R)≤3*k+30*x+6*zz+3*chg+(30):=by
 suffices hgoal:11*(g1-R)-(3*k+30*x+6*zz+3*chg)≤30 by linarith only[hgoal]
 have hyy0:0≤yy:=by rcases hyy with h | h<;>omega
 have hyy1:yy≤1:=by rcases hyy with h | h<;>omega
 have hep0:0≤2*ep-m:=by rcases hep with h | h<;>omega
 have hep1:2*ep-m≤1:=by rcases hep with h | h<;>omega
 by_contra! _bad
 let _l0 := _V 18 (_x0 _hO 104 0x6372a0512020001120608021a3800011a060d0c000100001d)
 let _l1 := _V 16 (_x0 _hT 88 0x13a01001f0001000f000300011c00010200011b)
 let _l2 := _V 22 0x168e1d0dce8c50cc028bd28b824ace89c5c95708e18810c653045304228384834782ce82004502875c0401027401
 let _l3 := _V 19 (_x0 _hP 112 0x10001001f00030001000f003f000100070001000f0001)
 let _l4 := _V 19 (_x0 _hP 88 0x11201001f00030001000f003f140317000001160f000100001b)
 let _l5 := _V 19 (_x0 _hO 128 0x10001001f00030001000f00010001000700010001)
 let _l6 := _V 18 (_x0 _hQ 96 0x1000f000300030001001f00010001000f000100010003)
 let _l7 := _V 18 (_x0 _hR 96 0xf000300030001001f00010001000f0001000100030001)
 let _l8 := _V 17 (_x0 _hS 80 0xf00030001001f00010001000f00010007000100030001)
 let _l9 := _V 16 (_x0 _hT 96 0x10001001f0001000f000300010001000f0001)
 let _l10 := _V 15 _h08
 let _l11 := _V 20 (_x0 _hU 88 0xf000300010001001f00010001000f000152032f0600035a0f00012d)
 let _l12 := _V 19 (_x0 _hV 126 0x10001001f0003000f0001003f000700010003000f0001)
 let _l13 := _V 18 (_x0 _hV 102 0x20373c072a013a1e64071e0c4e072b3c26010003000f0001000013)
 let _l14 := _V 17 (_x0 (_xL _h08 32 256 0xf) 0 0x13071301001b3a0d06023c01)
 let _l15 := _V 16 0x24384c351630042f4c2e262a3c272c20261e1f1a161926171f110c100c0b7801
 let _l16 := _V 15 0x24364c351630042f4c2e262a3c272c20131b1f1a16190c110c100c0b7801
 exact _go 24 (_B 13 (_B 6 (_B 3 (_B 1 (_L H) (_B 2 (_L P) (_L R))) (_B 4 (_L Vv) (_B 5 (_L a) (_L az)))) (_B 9 (_B 7 (_L chg) (_B 8 (_L e2) (_L ep))) (_B 11 (_B 10 (_L fw) (_L g)) (_B 12 (_L g1) (_L h))))) (_B 20 (_B 16 (_B 14 (_L k) (_B 15 (_L kr) (_L loss))) (_B 18 (_B 17 (_L m) (_L o)) (_B 19 (_L pb) (_L sc)))) (_B 23 (_B 21 (_L th) (_B 22 (_L wp) (_L x))) (_B 25 (_B 24 (_L yd) (_L yy)) (_B 26 (_L zd) (_L zz))))))
   (_B 29 (_B 14 (_B 7 (_B 3 (_B 1 (_L (_le (_v 22) (_a (_v 7) (_v 21)))) (_B 2 (_L (_le (_a (_v 7) (_v 21)) (_v 22))) (_L (_le (_n 16) (_v 0))))) (_B 5 (_B 4 (_L (_p (_v 1))) (_L (_le (_v 19) (_s (_a (_v 13) (_v 2)) (_v 11))))) (_B 6 (_L (_le (_s (_a (_v 13) (_v 2)) (_v 11)) (_v 19))) (_L (_le (_v 3) (_s (_v 14) (_m 2 (_v 22)))))))) (_B 10 (_B 8 (_L (_le (_s (_v 14) (_m 2 (_v 22))) (_v 3))) (_B 9 (_L (_p (_v 4))) (_L (_le (_v 1) (_a (_v 7) (_m 2 (_v 21))))))) (_B 12 (_B 11 (_L (_le (_a (_v 7) (_m 2 (_v 21))) (_v 1))) (_L (_p (_v 6)))) (_B 13 (_L (_le (_s (_v 11) (_v 0)) (_v 6))) (_L (_al (_bo (_bo (_le (_v 21) (_a (_v 10) (_v 25))) (_le (_a (_v 10) (_v 25)) (_v 21))) (_le (_a (_v 10) (_v 25)) (_a (_v 11) (_v 23)))) (_al (_bo (_bo (_le (_v 21) (_a (_v 11) (_v 23))) (_le (_a (_v 11) (_v 23)) (_v 21))) (_le (_a (_v 11) (_v 23)) (_a (_v 10) (_v 25)))) (_bo (_bo (_le (_a (_v 10) (_v 25)) (_a (_v 11) (_v 23))) (_le (_a (_v 11) (_v 23)) (_a (_v 10) (_v 25)))) (_le (_a (_v 10) (_v 25)) (_v 21)))))))))) (_B 21 (_B 17 (_B 15 (_L (_le (_v 13) (_m 2 (_v 14)))) (_B 16 (_L (_le (_m 2 (_v 14)) (_v 13))) (_L (_le (_s (_m 2 (_v 8)) (_n 2)) (_v 13))))) (_B 19 (_B 18 (_L (_p (_s (_m 2 (_v 8)) (_v 16)))) (_L (_le (_s (_m 2 (_v 8)) (_v 16)) (_n 1)))) (_B 20 (_L (_le (_a (_v 4) (_v 12)) (_a (_m 2 (_v 17)) (_v 24)))) (_L (_le (_a (_m 2 (_v 17)) (_v 24)) (_a (_v 4) (_v 12))))))) (_B 25 (_B 23 (_B 22 (_L (_p (_v 11))) (_L (_al (_bo (_bo (_le (_v 11) (_n 0)) (_le (_n 0) (_v 11))) (_bo (_le (_v 26) (_n 0)) (_le (_n 0) (_v 26)))) (_al (_bo (_bo (_le (_v 11) (_v 0)) (_le (_v 0) (_v 11))) (_bo (_bo (_le (_v 25) (_n 0)) (_le (_n 0) (_v 25))) (_bo (_le (_v 26) (_n 1)) (_le (_n 1) (_v 26))))) (_bo (_le (_m 2 (_v 0)) (_v 11)) (_bo (_bo (_le (_v 25) (_n 0)) (_le (_n 0) (_v 25))) (_bo (_le (_v 26) (_n 1)) (_le (_n 1) (_v 26))))))))) (_B 24 (_L (_le (_n (-1)) (_v 12))) (_L (_le (_v 15) (_g (_a (_v 17) (_m 2 (_v 9)))))))) (_B 27 (_B 26 (_L (_le (_g (_a (_v 17) (_m 2 (_v 9)))) (_v 15))) (_L (_p (_v 16)))) (_B 28 (_L (_le (_v 16) (_m 2 (_v 20)))) (_L (_le (_s (_s (_s (_v 10) (_n 1)) (_v 2)) (_v 18)) (_v 1)))))))) (_B 44 (_B 36 (_B 32 (_B 30 (_L (_le (_n (-1)) (_v 17))) (_B 31 (_L (_al (_bo (_le (_s (_s (_s (_v 20) (_v 8)) (_v 12)) (_n 1)) (_n 0)) (_bo (_le (_v 18) (_n 0)) (_le (_n 0) (_v 18)))) (_al (_bo (_p (_s (_s (_s (_v 20) (_v 8)) (_v 12)) (_n 1))) (_bo (_le (_s (_m 2 (_v 18)) (_s (_s (_s (_v 20) (_v 8)) (_v 12)) (_n 1))) (_n 0)) (_le (_n 0) (_s (_m 2 (_v 18)) (_s (_s (_s (_v 20) (_v 8)) (_v 12)) (_n 1)))))) (_bo (_p (_s (_s (_s (_v 20) (_v 8)) (_v 12)) (_n 1))) (_bo (_le (_s (_m 2 (_v 18)) (_s (_s (_s (_v 20) (_v 8)) (_v 12)) (_n 1))) (_n 1)) (_le (_n 1) (_s (_m 2 (_v 18)) (_s (_s (_s (_v 20) (_v 8)) (_v 12)) (_n 1))))))))) (_L (_al (_bo (_le (_v 8) (_s (_v 20) (_v 16))) (_le (_s (_v 8) (_n 1)) (_a (_v 4) (_m 2 (_v 2))))) (_bo (_le (_s (_s (_s (_v 20) (_v 16)) (_n 1)) (_v 4)) (_m 2 (_v 2))) (_le (_m 2 (_v 2)) (_s (_s (_s (_v 20) (_v 16)) (_n 1)) (_v 4)))))))) (_B 34 (_B 33 (_L (_le (_v 9) (_a (_v 21) (_s (_v 2) (_v 11))))) (_L (_le (_a (_v 21) (_s (_v 2) (_v 11))) (_v 9)))) (_B 35 (_L (_le (_m 4 (_v 5)) (_s (_s (_a (_a (_v 25) (_m 4 (_v 22))) (_m 3 (_v 3))) (_v 19)) (_v 26)))) (_L (_le (_s (_s (_a (_a (_v 25) (_m 4 (_v 22))) (_m 3 (_v 3))) (_v 19)) (_v 26)) (_m 4 (_v 5))))))) (_B 40 (_B 38 (_B 37 (_L (_le (_n (-11)) (_a (_a (_v 4) (_v 26)) (_m 4 (_v 19))))) (_L (_al (_le (_m 16 (_v 5)) (_m 5 (_v 0))) (_le (_m 6 (_v 0)) (_m 16 (_v 5)))))) (_B 39 (_L (_al (_bo (_le (_m 2 (_v 16)) (_v 20)) (_le (_v 15) (_n 2))) (_bo (_le (_v 20) (_m 2 (_v 16))) (_le (_v 15) (_a (_s (_m 2 (_v 16)) (_v 20)) (_n 2)))))) (_L (_le (_v 17) (_a (_m 2 (_v 7)) (_v 26)))))) (_B 42 (_B 41 (_L (_le (_a (_m 2 (_v 7)) (_v 26)) (_v 17))) (_L (_p (_v 21)))) (_B 43 (_L (_le (_v 20) (_a (_v 17) (_m 2 (_v 10))))) (_L (_le (_a (_v 17) (_m 2 (_v 10))) (_v 20))))))) (_B 51 (_B 47 (_B 45 (_L (_p (_v 23))) (_B 46 (_L (_le (_v 24) (_n 1))) (_L (_p (_v 25))))) (_B 49 (_B 48 (_L (_lt (_n 30) (_s (_m 11 (_s (_v 11) (_v 2))) (_a (_a (_a (_m 3 (_v 13)) (_m 30 (_v 22))) (_m 6 (_v 26))) (_m 3 (_v 6)))))) (_L (_p (_n 0)))) (_B 50 (_L (_p (_n 0))) (_L (_p (_n 0)))))) (_B 55 (_B 53 (_B 52 (_L (_p (_n 0))) (_L (_p (_n 0)))) (_B 54 (_L (_p (_n 0))) (_L (_p (_n 0))))) (_B 57 (_B 56 (_L (_p (_n 0))) (_L (_p (_n 0)))) (_B 58 (_L (_p (_n 0))) (_L (_p (_n 0)))))))))
   (_J 38 (_J 31 (_J 30 (_J 13 (_J 22 _l1 (_J 22 (_V 18 0x110e160c040bc98b6909ec08098784c6cc0696064984c7444c040c02e60249822600c0780281) _l8)) (_J 13 (_J 22 _l1 (_J 22 (_V 22 (_x2 _hN 120 0x120e004510bac93be4384938e73c0a24d9660165081b928798bb679e6d6015fcba3cd 32 0x1c00000f9)) (_V 22 (_x2 _hN 120 0x120ddf0db400ea00770137071a47424e9ee73e5a7a8c320a7f3942005d0400a80000d 34 0xb)))) (_J 22 _l1 (_J 22 (_V 22 (_x2 _hN 120 0x483801140adcd0035487eb8ad38e73c0a24d9660165081b928798bb679e6d6015fcba3cd 32 0x1c00000f9)) (_V 22 (_x2 _hN 120 0x48377c3601152a0d300770137071a47424e9ee73e5a7a8c320a7f3942005d0400a80000d 34 0xb)))))) (_J 30 (_J 13 (_J 22 _l9 (_J 22 _l15 _l8)) (_J 13 (_J 22 _l9 (_J 22 (_V 18 (_x0 _hW 112 0x1000f00030003001f00030001000f00010001000f)) (_V 18 (_x0 _hX 112 0xf00030003001f00030001000f00010001000f0001)))) (_J 22 _l9 (_J 22 (_V 19 (_x0 _hW 112 0x27387f0e200d00020003001f00030001000f00010001000f)) (_V 19 (_x0 _hX 112 0x27375f0d00020003001f00030001000f00010001000f0001)))))) (_J 13 (_J 22 _l16 (_J 22 _l15 _l8)) (_J 13 (_J 22 _l13 (_J 22 (_V 17 (_x2 _hZ 105 0x1a00b70389008900b7002202161c8383008127 27 0xfd)) (_V 17 (_x0 _hZ 96 0xf00030003001f00030001000f00030001000f0001)))) (_J 22 _l13 (_J 22 (_V 18 (_x2 _hZ 105 0x121c34078001b70309008900b7002202161c8383008127 27 0xfd)) (_V 18 (_x0 _hZ 96 0x24375c0d00020003001f00030001000f00030001000f0001)))))))) (_J 30 (_J 13 (_J 22 _l3 (_J 22 _l6 _l7)) (_J 13 (_J 22 _l3 (_J 22 (_V 20 (_x0 _h00 140 0x4000000f00000004000000300000004007c000c00000010007000f0001003f0001)) (_V 20 (_x2 _h00 140 0x38031800e0010000800400020b1390f92aaa620a710e72452e51befd5a0b7a69889 47 0xe00000bd)))) (_J 22 _l3 (_J 22 (_V 20 (_x0 _h00 140 0x4000000f000000040d1000300100004007c000c00000010007000f0001003f0001)) (_V 20 (_x2 _h00 140 0x38031800e0354000800000020b1390f92aaa620a710e72452e51befd5a0b7a69889 47 0xe00000bd)))))) (_J 30 (_J 13 (_J 22 _l4 (_J 22 _l6 _l7)) (_J 13 (_J 22 _l4 (_J 22 (_V 19 (_x2 _hQ 96 0x2438680e6a0d3006171d3a1c481c1a083f0b303244380c0c3a09 25 0x35)) (_V 19 (_x2 _hR 98 0x90dda034c0185c74e87120706820fc2cc0c910e03031c430841 26 0x3f)))) (_J 22 _l4 (_J 22 (_V 18 (_x0 _hQ 96 0x1000f000200030001001f00010001000f000100010003)) (_V 20 (_x2 _hR 98 0x90dd30d5a030c0185c74e87120706820fc2cc0c910e03031c430841 26 0x3f)))))) (_J 13 (_J 22 _l16 (_J 22 _l6 _l7)) (_J 13 (_J 22 _l12 (_J 22 (_V 20 (_x0 _hH 128 0x4836fcd534e811efca06d01c0004000400000070001000100030001)) (_V 20 (_x0 _hF 158 0x483764e811efca06d01c0004000400000070001000100030001)))) (_J 22 _l12 (_J 22 (_V 20 (_x0 _hH 128 0xf0001000300000004001c0004000400000070001000100030001)) (_V 20 (_x0 _hF 158 0x1000300000004001c0004000400000070001000100030001))))))))) (_J 31 (_J 30 (_J 13 (_J 22 _l1 (_J 22 _l10 (_V 17 (_x0 _hS 72 0xf00030001001f00010001000f0001110302000003000101)))) (_J 13 (_J 22 _l1 (_J 22 (_V 22 (_x0 _h01 96 0x4003c0004000c0004000c0004007c000c00000010007000f0001003f00010003)) (_V 22 (_x0 _h02 110 0xf00010003000100030001001f000300000004001c003c000400fc0004000c0000001)))) (_J 22 _l1 (_J 22 (_V 22 (_x0 _h01 96 0x363824d07ad429ee920cb004000c0004007c000c00000010007000f0001003f00010003)) (_V 22 (_x0 _h02 110 0xd8dd4b50a7ba4832c0100030001001f000300000004001c003c000400fc0004000c0000001)))))) (_J 30 (_J 13 (_J 22 _l0 (_J 22 _l10 _l14)) (_J 13 (_J 22 _l0 (_J 22 (_V 22 (_x2 _hG 112 0xe760276020006231b271e1b03690675065b0d1838623e01063c0e9b01 25 0x3800047)) (_V 22 (_x0 _hG 160 0x1000306017007001f00010001000700010001003f0001)))) (_J 22 _l0 (_J 22 (_V 22 (_x2 _hG 112 0xe760276020606531b271e1b03690675065b0d1838623e01063c0e9b01 25 0x3800047)) (_V 22 (_x0 _hG 160 0x1000300010007001f00010001000700010001003f0001)))))) (_J 13 (_J 22 (_V 15 (_x0 _h08 225 0x7)) (_J 22 _l10 _l14)) (_J 13 (_J 22 (_V 14 0x48362c30082f9829782758202a1f4c1d011b2c192d111810180bf001) (_J 22 (_V 20 (_x0 _hE 172 0x3c0000001000000040004007c0004000400000070001003f0003)) (_V 17 (_x0 _hM 160 0x1000100010001000100070001)))) (_J 22 (_V 16 0x123626340b30022f262e132a1e271620011f1d1e0b191d1715110610060b3c01) (_J 22 (_V 22 0x27385837703570340c310430042f0f2d702c3c27032408201a1d021b04190f170f1306110c0b0c0458027801) (_V 22 0x2737703570340c310430042f0f2d702c3c27032408201a1d021b04190f1764160f1306110c0c0c04bc027801))))))) (_J 30 (_J 13 (_J 22 _l5 (_J 22 (_J 37 _l2 (_V 22 (_x0 _h03 112 0x1000300010001001f00010001000f0003000100010001000700030001))) (_V 19 (_x0 _hU 90 0xd0e16805b0186c0c6401a0015c1584099819a0fc0004cc051c040004b)))) (_J 13 (_J 22 _l5 (_J 22 (_V 20 _h09) (_V 20 (_x2 _h09 96 0xf2a013e033e01001b090235013f071f0c153802020c060e0c2501 25 0x3bf)))) (_J 22 _l5 (_J 22 (_V 20 (_x0 _h09 249 0x1001f)) (_V 20 (_x2 _h09 96 0xf2a013c030001001b090235013f071f0c153802020c060e0c2501 25 0x3bf)))))) (_J 30 (_J 13 (_J 22 _l0 (_J 22 (_J 37 _l2 (_V 24 (_x0 _h03 113 0xe1c311a8305bd83190e138fa68d2d04210720051d83081f8b9d168214059d861783))) _l11)) (_J 13 (_J 22 _l0 (_J 22 (_V 20 (_x0 _h05 112 0x1000f00030001001f00030001000f0001003f00010003000f)) (_V 20 (_x0 _h06 126 0xf00030001001f00030001000f0001003f00010003000f0001)))) (_J 22 _l0 (_J 22 (_V 21 (_x0 _h05 112 0x4838d00e740d00020001001f00030001000f0001003f00010003000f)) (_V 21 (_x0 _h06 126 0x4837a40d00020001001f00030001000f0001003f00010003000f0001)))))) (_J 13 (_J 22 (_V 19 0x34366e3502321f30062f6e2e392a58273e20041c2b1b1f190217041613111210120b0409b401) (_J 22 (_J 37 _l2 (_V 24 (_x0 _h03 113 0xe1c311a8305bd83190e138fa68d2d04210720051d83371e831e96822b059d860803))) _l11)) (_J 13 (_J 22 (_V 18 0x48360230082f3b2dec29782704202a1f161b02193b1754163b1318111810180b1108f001) (_J 22 (_V 20 (_x2 _h07 120 0x54007c007c0000041b0163007e003e032a07020027066f 26 0x1c0003f)) (_V 20 (_x0 _h07 89 0x7800080018000800f8001800080038007801f8f021607800080000d)))) (_J 22 (_V 21 0x12360a320c30082f162d0a2a42271820161f141c111b0c192017401616131d111810180b6c095803f001) (_J 22 (_V 20 (_x2 _h07 120 0x54007c0078007c041b0163007e003e032a07020027066f 26 0x1c0003f)) (_V 20 (_x0 _h07 89 0x780008201be00800f8001800080038007801f8f021607800080000d))))))))))
   48
   ⟨⟨⟨⟨⟨(hDeq).le, ⟨(hDeq).ge, hH⟩⟩, ⟨⟨hP, (hSeq).le⟩, ⟨(hSeq).ge, (hVeq).le⟩⟩⟩, ⟨⟨(hVeq).ge, ⟨ha, (hcf).le⟩⟩, ⟨⟨(hcf).ge, hchg⟩, ⟨hchgLo, (hcr).imp (fun _x => ⟨⟨((_x).1).le, ((_x).1).ge⟩, (_x).2⟩) (fun _x => (_x).imp (fun _x => ⟨⟨((_x).1).le, ((_x).1).ge⟩, (_x).2⟩) (fun _x => ⟨⟨((_x).1).le, ((_x).1).ge⟩, (_x).2⟩))⟩⟩⟩⟩, ⟨⟨⟨(hdeq).le, ⟨(hdeq).ge, hdl⟩⟩, ⟨⟨hep0, hep1⟩, ⟨(hff).le, (hff).ge⟩⟩⟩, ⟨⟨⟨hg1_0, (hg1c).imp (fun _x => ⟨⟨((_x).1).le, ((_x).1).ge⟩, ⟨((_x).2).le, ((_x).2).ge⟩⟩) (fun _x => (_x).imp (fun _x => ⟨⟨((_x).1).le, ((_x).1).ge⟩, ⟨⟨(((_x).2).1).le, (((_x).2).1).ge⟩, ⟨(((_x).2).2).le, (((_x).2).2).ge⟩⟩⟩) (fun _x => ⟨(_x).1, ⟨⟨(((_x).2).1).le, (((_x).2).1).ge⟩, ⟨(((_x).2).2).le, (((_x).2).2).ge⟩⟩⟩))⟩, ⟨hh, (hloss).le⟩⟩, ⟨⟨(hloss).ge, hm⟩, ⟨hmcap, hmp⟩⟩⟩⟩⟩, ⟨⟨⟨⟨ho, ⟨(hpb).imp (fun _x => ⟨(_x).1, ⟨((_x).2).le, ((_x).2).ge⟩⟩) (fun _x => (_x).imp (fun _x => ⟨(_x).1, ⟨((_x).2).le, ((_x).2).ge⟩⟩) (fun _x => ⟨(_x).1, ⟨((_x).2).le, ((_x).2).ge⟩⟩)), (hpe).imp (fun _x => _x) (fun _x => ⟨(_x).le, (_x).ge⟩)⟩⟩, ⟨⟨(hpeq).le, (hpeq).ge⟩, ⟨(hratio).le, (hratio).ge⟩⟩⟩, ⟨⟨⟨hres, hrg⟩, ⟨hsc, (hsf).le⟩⟩, ⟨⟨(hsf).ge, hwp⟩, ⟨(hwr).le, (hwr).ge⟩⟩⟩⟩, ⟨⟨⟨hyd, ⟨hyy1, hzd⟩⟩, ⟨⟨_bad, (le_refl (0 : ℤ))⟩, ⟨(le_refl (0 : ℤ)), (le_refl (0 : ℤ))⟩⟩⟩, ⟨⟨⟨(le_refl (0 : ℤ)), (le_refl (0 : ℤ))⟩, ⟨(le_refl (0 : ℤ)), (le_refl (0 : ℤ))⟩⟩, ⟨⟨(le_refl (0 : ℤ)), (le_refl (0 : ℤ))⟩, ⟨(le_refl (0 : ℤ)), (le_refl (0 : ℤ))⟩⟩⟩⟩⟩⟩
   (by decide +kernel)
private theorem hcr_of {k:TerminalSiteKind} {n:TerminalPointNumbers}
  (data:TerminalPointRows k n):
  (n.crossPolynomial=n.firstNumerator+n.secondDenominator ∧
   n.firstNumerator+n.secondDenominator≤n.secondNumerator+n.firstDenominator) ∨
  (n.crossPolynomial=n.secondNumerator+n.firstDenominator ∧
   n.secondNumerator+n.firstDenominator≤n.firstNumerator+n.secondDenominator) ∨
  (n.firstNumerator+n.secondDenominator=n.secondNumerator+n.firstDenominator ∧
   n.firstNumerator+n.secondDenominator≤n.crossPolynomial):=by
 have h1:=data.cross_low
 have h2:=data.cross_upper_first
 have h3:=data.cross_upper_second
 omega
private theorem hep_of (n:TerminalPointNumbers):
  2*n.halfPole-n.effectivePole=0∨2*n.halfPole-n.effectivePole=1:=by
 unfold TerminalPointNumbers.halfPole;omega
private theorem hsc_of {k:TerminalSiteKind} {n:TerminalPointNumbers}
  (data:TerminalPointRows k n):
  (2*n.effectivePole≤n.wronskianOrder∧n.shiftedLoss≤2*k.lowAllowance) ∨
  (n.wronskianOrder≤2*n.effectivePole ∧
   n.shiftedLoss≤2*n.effectivePole-n.wronskianOrder+2*k.lowAllowance):=by
 have h:=data.shift_cap
 rcases le_total (2*n.effectivePole) n.wronskianOrder with hle | hle
 ·left;exact ⟨hle,by rw[max_eq_left (by omega)] at h;omega⟩
 ·right;exact ⟨hle,by rw[max_eq_right (by omega)] at h;omega⟩
private theorem hpe_of {k:TerminalSiteKind} {n:TerminalPointNumbers}
  (data:TerminalPointRows k n):
  (n.halfPole≤n.wronskianOrder-n.effectivePole ∧
   n.halfPole-k.lowAllowance≤n.leading+2*n.firstDirection) ∨
  n.wronskianOrder-n.effectivePole-k.lowAllowance-n.leading=2*n.firstDirection:=by
 by_cases h:n.halfPole>n.wronskianOrder-n.effectivePole
 ·exact Or.inr (data.polar_exact h)
 ·left
  have hle:n.halfPole≤n.wronskianOrder-n.effectivePole:=le_of_not_gt h
  have hp:=data.polar_lower
  rw[min_eq_left hle] at hp
  exact ⟨hle,hp⟩
private theorem hpb_of {k:TerminalSiteKind} {n:TerminalPointNumbers}:
  let rem:=n.wronskianOrder-n.halfPole-n.middle-k.lowAllowance
  (rem≤0∧n.middlePayment k.lowAllowance=0) ∨
  (0≤rem∧2*n.middlePayment k.lowAllowance-rem=0) ∨
  (0≤rem∧2*n.middlePayment k.lowAllowance-rem=1):=by
 dsimp only[TerminalPointNumbers.middlePayment]
 set rem:=n.wronskianOrder-n.halfPole-n.middle-k.lowAllowance
 rcases le_total rem 0 with hle | hle
 ·left;exact ⟨hle,by rw[max_eq_left hle];decide⟩
 ·right
  rw[max_eq_right hle]
  omega
theorem TerminalPointRows.uCV3 {k:TerminalSiteKind} {n:TerminalPointNumbers}
  (data:TerminalPointRows k n) (az orderH charge:ℤ) (hH:16≤orderH)
  (ratioOrder:4*az=n.secondDenominator+4*n.terminalDenominator +
   3*n.terminalVOrder-n.resultantDirection-n.finalSource)
  (chargeNonnegative:0≤charge) (chargeLower:n.secondNumerator-orderH≤charge)
  (g1ZeroOrH:n.secondNumerator≤0∨orderH≤n.secondNumerator)
  (g1HOr2H:n.secondNumerator≤orderH∨2*orderH≤n.secondNumerator)
  (ratioGap:16*az≤5*orderH∨6*orderH≤16*az):
  11*(n.secondNumerator-n.firstDirection)≤3*n.determinant+30*n.terminalDenominator+6*n.finalSource+3*charge+k.u4o:=by
 have hsc:=hsc_of data
 have hpe:=hpe_of data
 have hpb:=hpb_of (k:=k) (n:=n)
 have hg1_ext:k.isNode=0 →
   (n.secondNumerator=0∧n.finalSource=0)∨(n.secondNumerator=0∧n.finalSource=1) ∨
   (n.secondNumerator=orderH∧n.secondDenominator=0∧n.finalSource=0) ∨
   (2*orderH≤n.secondNumerator∧n.secondDenominator=0∧n.finalSource=0):=by
  intro hk
  have hg0:=data.second_numerator_nonneg
  rcases g1ZeroOrH with h0 | h1
  ·have h0':n.secondNumerator=0:=by omega
   rcases data.second_source_simple with hz | hz
   ·exact Or.inl ⟨h0',hz⟩
   ·exact Or.inr (Or.inl ⟨h0',hz⟩)
  ·have hzd:n.secondDenominator=0:=by rcases data.coprime_second with h | h<;>omega
   have hzz:=data.exteriorY1 hk (by omega)
   rcases g1HOr2H with hle | hge
   ·exact Or.inr (Or.inr (Or.inl ⟨by omega,hzd,hzz⟩))
   ·exact Or.inr (Or.inr (Or.inr ⟨hge,hzd,hzz⟩))
 have hg1_node:k.isNode=1 →
   (n.secondNumerator=0∧n.finalSource=0) ∨
   (n.secondNumerator=orderH∧n.secondDenominator=0∧n.finalSource=1) ∨
   (2*orderH≤n.secondNumerator∧n.secondDenominator=0∧n.finalSource=1):=by
  intro hk
  have hg0:=data.second_numerator_nonneg
  have hzz:=data.originY1 hk
  rcases g1ZeroOrH with h0 | h1
  ·have h0':n.secondNumerator=0:=by omega
   rw[h0'] at hzz;simp at hzz;exact Or.inl ⟨h0',hzz⟩
  ·have hzd:n.secondDenominator=0:=by rcases data.coprime_second with h | h<;>omega
   rw[if_pos (by omega)] at hzz
   rcases g1HOr2H with hle | hge
   ·exact Or.inr (Or.inl ⟨by omega,hzd,hzz⟩)
   ·exact Or.inr (Or.inr ⟨hge,hzd,hzz⟩)
 cases k with
 | exterior=>
  simp only[TerminalSiteKind.lowAllowance,TerminalSiteKind.u4o,mul_zero,add_zero,sub_zero] at hsc hpe hpb ⊢
  have hgoal:=uCVx
   n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
   n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
   n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
   n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
   n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
   data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
   (by simpa [TerminalSiteKind.lowAllowance] using data.uiX)
   data.first_numerator_nonneg data.second_numerator_nonneg
   data.first_denominator_nonneg data.second_denominator_nonneg
   data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
   data.first_source_simple data.first_factor data.second_factor data.wronskian
   (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
   hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
   data.umD (hcr_of data)
   data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
   charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_ext rfl) ratioGap
  simpa [TerminalPointNumbers.signedCost] using hgoal
 | high=>
  simp only[TerminalSiteKind.lowAllowance,TerminalSiteKind.u4o,mul_zero,add_zero,sub_zero] at hsc hpe hpb ⊢
  have hgoal:=uCVy
   n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
   n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
   n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
   n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
   n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
   (data.high_leading rfl) (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
   (by simpa [TerminalSiteKind.lowAllowance] using data.uiX)
   data.first_numerator_nonneg data.second_numerator_nonneg
   data.first_denominator_nonneg data.second_denominator_nonneg
   data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
   data.first_source_simple data.first_factor data.second_factor data.wronskian
   (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
   hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
   data.umD (hcr_of data)
   data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
   (by have:=data.high_resultant rfl (Or.inl rfl);omega)
   charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap
  simpa [TerminalPointNumbers.signedCost] using hgoal
 | exception=>
  simp only[TerminalSiteKind.lowAllowance,TerminalSiteKind.u4o,mul_zero,add_zero,sub_zero] at hsc hpe hpb ⊢
  have hgoal:=uCVw
   n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
   n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
   n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
   n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
   n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
   (data.exception_leading rfl) (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
   (by simpa [TerminalSiteKind.lowAllowance] using data.uiX)
   data.first_numerator_nonneg data.second_numerator_nonneg
   data.first_denominator_nonneg data.second_denominator_nonneg
   data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
   data.first_source_simple data.first_factor data.second_factor data.wronskian
   (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
   hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
   data.umD (hcr_of data)
   data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
   (by have:=data.high_resultant rfl (Or.inr (Or.inl rfl));omega)
   charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap
  simpa [TerminalPointNumbers.signedCost] using hgoal
 | three=>
  simp only[TerminalSiteKind.lowAllowance,TerminalSiteKind.u4o,mul_zero,add_zero,sub_zero] at hsc hpe hpb ⊢
  have hgoal:=uCV0
   n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
   n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
   n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
   n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
   n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 0)
   (data.three_leading rfl) (data.three_middle rfl)
   (by simpa [TerminalSiteKind.lowAllowance] using data.uiX)
   data.first_numerator_nonneg data.second_numerator_nonneg
   data.first_denominator_nonneg data.second_denominator_nonneg
   data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
   data.first_source_simple data.first_factor data.second_factor data.wronskian
   (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
   hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
   data.umD (hcr_of data)
   data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
   (by have:=data.three_resultant rfl;omega)
   charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap
  simpa [TerminalPointNumbers.signedCost] using hgoal
 | one=>
  simp only[TerminalSiteKind.lowAllowance,TerminalSiteKind.u4o,mul_one] at hsc hpe hpb ⊢
  have hgoal:=uCVz
   n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
   n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
   n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
   n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
   n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 1)
   data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
   (by simpa [TerminalSiteKind.lowAllowance] using data.uiX)
   data.first_numerator_nonneg data.second_numerator_nonneg
   data.first_denominator_nonneg data.second_denominator_nonneg
   data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
   data.first_source_simple data.first_factor data.second_factor data.wronskian
   (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
   hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
   data.umD (hcr_of data)
   data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
   (by have:=data.one_resultant rfl;omega)
   charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap
  simpa [TerminalPointNumbers.signedCost] using hgoal
 | zero=>
  simp only[TerminalSiteKind.lowAllowance,TerminalSiteKind.u4o,mul_one] at hsc hpe hpb ⊢
  have hgoal:=uCV1
   n.leading n.middle n.firstCoefficient n.firstNumerator n.secondNumerator
   n.firstDenominator n.secondDenominator n.crossOrder n.crossPolynomial n.effectivePole
   n.initialSource n.finalSource n.secondCoefficient n.wronskianOrder n.determinant
   n.determinantRoot n.shiftedLoss n.firstDirection n.firstCompanion n.terminalDenominator
   n.terminalVOrder n.resultantDirection n.halfPole (n.middlePayment 1)
   data.leading_nonneg (by simpa [TerminalSiteKind.lowAllowance] using data.middle_lower)
   (by simpa [TerminalSiteKind.lowAllowance] using data.uiX)
   data.first_numerator_nonneg data.second_numerator_nonneg
   data.first_denominator_nonneg data.second_denominator_nonneg
   data.cross_nonneg data.cross_polynomial_nonneg data.effective_pole_nonneg data.effective_pole_cap
   data.first_source_simple data.first_factor data.second_factor data.wronskian
   (hep_of n) (by simpa [TerminalSiteKind.lowAllowance] using data.determinant_lower)
   hsc hpe (by simpa [TerminalSiteKind.lowAllowance] using data.middle_plane) hpb
   data.umD (hcr_of data)
   data.phi_eq data.det_eq data.loss data.D_eq data.V_eq data.S_eq
   (by have:=data.zero_resultant rfl;omega)
   charge orderH az hH chargeNonnegative chargeLower ratioOrder (hg1_node rfl) ratioGap
  simpa [TerminalPointNumbers.signedCost] using hgoal
