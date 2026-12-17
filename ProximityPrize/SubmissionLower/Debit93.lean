/- Adapted for Koala6993 (A = 179506, window 2412..2669) from the 69.92
   middle-window proof (Codex GPT-6 math lane) and gunjoh001's Apache-2.0
   sources (8991a39f, d4cc60c3, e02d44a6, c11d6c77). -/
import ProximityPrize.SubmissionLower.Affine93
import ProximityPrize.SubmissionLower.RectPrice92
import ProximityPrize.SubmissionLower.Seal10Banks
import ProximityPrize.SubmissionLower.R6966ProofNativeWitnessBank

/- Heterogeneous bounds for each native coordinate. Codex GPT-6, adapting
   the private Debit6990, Half6990, Supply6990 and the rectangular ranks
   of gunjoh001 8991a39f (Apache-2.0). No order-strip conjecture is used. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 24000
namespace Research6966.Debit93
open _root_.Research6969
noncomputable section

private theorem bank_ok (m b j u N P : ℕ)
    (jm : 2 * j ≤ m) (mb : m + j ≤ b + 1) (jb : 2 * j ≤ b) (small : b < K1.p)
    (rows : 262144 * P1_7_1_2.sixPerNode (m - 2 * j) j = 6 * N)
    (pole : Nat.ble (Nat.add (PoleAffine6970.chargePrefix (b + 1) (j + 1) (b - j + 1))
      (ZPoleFast.tailSumF b j (Nat.mul 2 j))) P = true) :
    P3_7_1.BankOK ⟨⟨m, b, j, u⟩, N, P⟩ := by
  have actual := P1_7_1_2.six_nodeRows ⟨m, b, j, u⟩ jm mb
  change 6 * P1_7_1.nodeRows ⟨m, b, j, u⟩ = 262144 * P1_7_1_2.sixPerNode (m - 2 * j) j at actual
  rw [rows] at actual
  exact ⟨by change P1_7_1.nodeRows ⟨m, b, j, u⟩ = N; omega, ZPoleFast.certified_of_fast b j P jb pole, small⟩

def bank : P1_7.Bank := ⟨⟨2884,4008,900,460000⟩,739875361914880,7288835133962⟩
theorem rank : P3_7_1.BankOK bank :=
  bank_ok 2884 4008 900 460000 739875361914880 7288835133962 (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
open Koala6980.Part29 (fullVolume jetSlots)
set_option maxHeartbeats 4000000

theorem volume_line {h t : ℕ} (lo : 2412 ≤ h) (hi : h ≤ 2669)
    (wide : 4008*(131071-h) < t) (top : t ≤ 517695304) :
    fullVolume 4008 900 t (131071-h) + 3206659*(517695304-t) =
      744386152085062 + (h-2412)*7117166586 := by
  unfold fullVolume
  omega

def demand (x y r cost : ℕ) : ℕ :=
  (x+y+2)*7288835133962 + 2*(cost+(x+1)*(y+1)*3206659*r)

theorem extend_height {h z q : ℕ} (lo : 2412 ≤ h)
    (test : 2412*q < z*4510790170182) :
    h*q < z*(4510790170182+(h-2412)*7117166586) := by
  have bound : q ≤ z*7117166586 := by omega
  have more := Nat.mul_le_mul_left (h-2412) bound
  calc
    h*q = 2412*q + (h-2412)*q := by rw [← Nat.add_mul, Nat.add_sub_of_le lo]
    _ < z*4510790170182 + (h-2412)*(z*7117166586) := Nat.add_lt_add_of_lt_of_le test more
    _ = _ := by ring

theorem supply_line {h x y r cost : ℕ} (lo : 2412 ≤ h) (hi : h ≤ 2669) (small : r ≤ 200)
    (test : 2412*demand x y r cost < (x+1)*(y+1)*4510790170182) :
    (x+1)*(y+1)*739875361914880 + h*(x+y+2)*7288835133962 + 2*h*cost <
      (x+1)*(y+1)*fullVolume 4008 900 (517695304-2*h*r) (131071-h) := by
  have le := Nat.mul_le_mul_left (2*h) small
  have wide : 4008*(131071-h) < 517695304-2*h*r := by omega
  have eq := volume_line lo hi wide (Nat.sub_le _ _)
  rw [Nat.sub_sub_self (by omega : 2*h*r ≤ 517695304)] at eq
  have aux := extend_height lo test
  unfold demand at aux
  apply (add_lt_add_iff_right ((x+1)*(y+1)*(3206659*(2*h*r)))).mp
  rw [← Nat.mul_add ((x+1)*(y+1)) (fullVolume _ _ _ _) _, eq]
  calc
    _ = (x+1)*(y+1)*739875361914880 +
        h*((x+y+2)*7288835133962 + 2*(cost+(x+1)*(y+1)*3206659*r)) := by ring
    _ < (x+1)*(y+1)*739875361914880 +
        (x+1)*(y+1)*(4510790170182+(h-2412)*7117166586) := Nat.add_lt_add_left aux _
    _ = _ := by ring
#print axioms supply_line
open Koala6980.Part29 (jetSlots jetSlots_eq)
open HelperBankRank (cells)
open HelperAvoidance (debitAt rectSlots power)
open HelperWindowGrouping (sumCount sumCount_eq)
open K1_14 (Shape)
open Finset
set_option maxHeartbeats 3000000

theorem cells_bound (s : Shape) (h W k a L : ℕ) :
    (cells s h W k a 1 L).card ≤ jetSlots (s.B+1-k*a) (s.J+1-k) := by
  unfold cells
  split
  · rename_i ok
    simp only [Nat.mul_one] at ok ⊢
    unfold PadeFiltered.physicalWindow
    apply (Finset.card_filter_le _ _).trans
    rw [jetSlots_eq, show s.B-k*a+1=s.B+1-k*a by omega, show s.J-k+1=s.J+1-k by omega]
  · simp

theorem slots_bound (U d : Fin 2 → ℕ) (k : ℕ) :
    rectSlots U d k ≤ (U 0+1-k*d 0)*(U 1+1-k*d 1) := by
  unfold rectSlots
  split
  · rename_i ok
    have h0 := ok 0
    have h1 := ok 1
    unfold KoalaRect.area
    exact Nat.mul_le_mul (by dsimp; omega) (by dsimp; omega)
  · exact Nat.zero_le _

def layer (B J a x y d e i : ℕ) :=
  jetSlots (B+1-(i+1)*a) (J+1-(i+1)) * ((x+1-(i+1)*d)*(y+1-(i+1)*e))

theorem debit_bound (s : Shape) {h N : ℕ} (hp : 0<h) (np : 0<N) (a L : ℕ)
    (U d : Fin 2 → ℕ) (n : ℕ)
    (last : U 0+1 ≤ (n+1)*d 0 ∨ U 1+1 ≤ (n+1)*d 1 ∨ s.B+1 ≤ (n+1)*a) :
    (∑ W ∈ range N, debitAt s h N W a 1 L (rectSlots U d)) ≤
      2*h*sumCount (layer s.B s.J a (U 0) (U 1) (d 0) (d 1)) n := by
  let f := layer s.B s.J a (U 0) (U 1) (d 0) (d 1)
  have tail : ∀ i, n ≤ i → f i = 0 := by
    intro i hi
    have le : n+1 ≤ i+1 := by omega
    rcases last with h0|h1|hb
    · simp [f,layer,Nat.sub_eq_zero_of_le (h0.trans (Nat.mul_le_mul_right _ le))]
    · simp [f,layer,Nat.sub_eq_zero_of_le (h1.trans (Nat.mul_le_mul_right _ le))]
    · simp [f,layer,Nat.sub_eq_zero_of_le (hb.trans (Nat.mul_le_mul_right _ le)),jetSlots]
  have bound := K1_13_4_4.cutoff_sum_le (W := N-1) (by omega : 0<2*h)
    (fun W => debitAt s h N W a 1 L (rectSlots U d)) f
    (fun W _ => by
      dsimp only [debitAt,power,f,layer]
      rw [Nat.add_comm 1]
      exact Nat.mul_le_mul (cells_bound ..) (slots_bound ..)) tail
  rw [Nat.sub_add_cancel np] at bound
  rw [sumCount_eq]
  exact bound
#print axioms debit_bound
-- physical tests
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
def Receipt (a d e x y r n cost : ℕ) : Prop :=
  (x+1 ≤ (n+1)*d ∨ y+1 ≤ (n+1)*e ∨ 4009 ≤ (n+1)*a) ∧
  r ≤ 200 ∧ x+y ≤ 460000 ∧
  sumCount (layer 4008 900 a x y d e) n = cost ∧
  2412*demand x y r cost < (x+1)*(y+1)*4510790170182

theorem positive {h a d e x y r n cost : ℕ} (lo : 2412 ≤ h) (hi : h ≤ 2669)
    (row : Receipt a d e x y r n cost) (L : ℕ) (U w : Fin 2 → ℕ)
    (ux : U 0=x) (uy : U 1=y) (wd : w 0=d) (we : w 1=e) :
    KoalaRect.rectDebit h bank.nodeRows bank.poleMoment U +
      (∑ W ∈ range (517695304-2*h*r), debitAt bank.shape h (517695304-2*h*r) W a 1 L (rectSlots U w)) <
      KoalaRect.area U * K1_14.shapeSum bank.shape (fun q j => 517695304-2*h*r+j-q*(131071-h)) := by
  obtain ⟨last,small,_,total,test⟩ := row
  have le := Nat.mul_le_mul_left (2*h) small
  have wide : 4008*(131071-h) < 517695304-2*h*r := by omega
  have b := debit_bound bank.shape (by omega : 0<h) (by omega : 0<517695304-2*h*r) a L U w n
    (by rw [ux,uy,wd,we]; exact last)
  rw [ux,uy,wd,we] at b
  change _ ≤ 2*h*sumCount (layer 4008 900 a x y d e) n at b
  rw [total] at b
  apply (Nat.add_le_add_left b _).trans_lt
  rw [← Koala6980.Part29.fullVolume_eq bank.shape (by decide) (by change 900 < 131071-h; omega) wide]
  unfold KoalaRect.rectDebit KoalaRect.area
  rw [ux,uy]
  exact supply_line lo hi small test
#print axioms positive

instance (a d e x y r n cost:ℕ) : Decidable (Receipt a d e x y r n cost) := by
  unfold Receipt
  infer_instance

theorem flip {a d e x y r n cost : ℕ} (h : Receipt a d e x y r n cost) :
    Receipt a e d y x r n cost := by
  obtain ⟨tail,sm,box,eq,fee⟩ := h
  refine ⟨by tauto,sm,by omega,?_,?_⟩
  · have rev : layer 4008 900 a y x e d = layer 4008 900 a x y d e := by
      funext i
      unfold layer
      rw [Nat.mul_comm (y+1-(i+1)*e)]
    rw [rev,eq]
  · unfold demand at *
    rw [Nat.add_comm y x, Nat.mul_comm (y+1) (x+1)]
    exact fee

open K1_14 (Equation Jet)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (Parent Surface SeedField)
open PadeNativeQuotient (Native axis)

variable {h : ℕ} {D : PoleData h} {G : Pade.Row SeedField} {H : Equation}
    {parents : Finset Surface} {env : Shape}
def Valid (P : Jet) (H : Equation) (d e x q : ℕ) : Prop :=
  ∀ z : Fin 2, d ≤ axis P z → e ≤ axis P (1-z) →
    q * KoalaRect.axisDegree H z ≤ x + 900 * axis P z

structure Context (Crt : CRTLift D) (word : K1.I → K1_14.L) (N : Native G)
    (parents : Finset Surface) (H : Equation) (env : Shape) : Prop where
  lo : 2412 ≤ h
  hi : h ≤ 2669
  gp : G.primitive
  chosen : NativeWitnessBank.witnessed N parents H
  seeded : K1_14_2.UsesSeed N.poly
  fits : TerminalBanks.inside bank.shape env
  geo : ∀ q ∈ parents, Parent q
  pass : ∀ q ∈ parents, TerminalBanks.Pass Crt word 179506 env q

variable {Crt : CRTLift D} {word : K1.I → K1_14.L} {N : Native G}
theorem valid {a d e x y r n cost : ℕ} (ctx : Context Crt word N parents H env)
    (phys : HelperPhysicalModel.Model Crt N.poly) (ga : G.graphDegree = a)
    (row : Receipt a d e x y r n cost) :
    Valid N.poly H d e x (r+1) := by
  intro z hz ho
  let U : Fin 2 → ℕ := fun j => if j=z then x else y
  let w : Fin 2 → ℕ := fun j => if j=z then d else e
  have low : ∀ j, w j ≤ axis N.poly j := by
    intro j
    fin_cases z <;> fin_cases j
    · exact hz
    · exact ho
    · exact ho
    · exact hz
  have lo := ctx.lo
  have hi := ctx.hi
  have small := row.2.1
  have room := row.2.2.1
  have box : U 0 + U 1 ≤ bank.shape.U := by
    change U 0 + U 1 ≤ 460000
    fin_cases z
    · exact room
    · exact (Nat.add_comm y x).trans_le room
  have le := Nat.mul_le_mul_left (2*h) small
  have wide : 4008*(131071-h) < 517695304-2*h*r := by omega
  have pos : KoalaRect.rectDebit h bank.nodeRows bank.poleMoment U +
      (∑ W ∈ range (517695304-2*h*r), debitAt bank.shape h (517695304-2*h*r) W G.graphDegree 1 0 (rectSlots U w)) <
      KoalaRect.area U * K1_14.shapeSum bank.shape (fun q j => 517695304-2*h*r+j-q*(131071-h)) := by
    rw [ga]
    fin_cases z
    · exact positive lo hi row 0 U w rfl rfl rfl rfl
    · exact positive lo hi (flip row) 0 U w rfl rfl rfl rfl
  have out := NativeWitnessBank.rectangle (s := bank.shape) (agreement := 179506)
    (r := r) (top := 517695304-2*h*r) (by omega : 0<h) (by omega) Crt word N ctx.gp phys
    ctx.chosen U w (axis N.poly) ctx.seeded (by decide) (by decide) (Nat.zero_le _) low
    (fun j i k => (PadeNativeQuotient.axis_le N.poly k _).mp le_rfl j i)
    box wide.le (by omega) rank.nodes.le rank.moment.1 pos
    (by change _ < 2884*179506; omega) ctx.fits ((Nat.add_le_add_right small 1).trans_lt (by decide : 200+1 < K1.p)) ctx.geo ctx.pass
  have cap := out.2 z
  rw [show U z = x by simp [U]] at cap
  exact cap
#print axioms valid

def Cover (P : Jet) (H : Equation) (l w start : ℕ) (bands:List (ℕ × ℕ)) : Prop :=
  ∀ i, start ≤ i → i ≤ w → ∃ t ∈ bands, i ≤ t.1 ∧
    ∃ d e x q, Valid P H d e x q ∧ d ≤ i ∧ e ≤ l-i ∧ x+900*i < q*(t.2+1)

theorem step {P : Jet} {H : Equation} {d e x q l w start stop c:ℕ}
    {ts:List (ℕ × ℕ)} (row:Valid P H d e x q)
    (ok:d≤start ∧ e≤l-stop ∧ x+900*stop<q*(c+1)) (tail:Cover P H l w (stop+1) ts) :
    Cover P H l w start ((stop,c)::ts) := by
  intro i lo hi
  by_cases sm : i ≤ stop
  · exact ⟨_,List.mem_cons_self,sm,d,e,x,q,row,ok.1.trans lo,ok.2.1.trans (Nat.sub_le_sub_left sm l),
      (Nat.add_le_add_left (Nat.mul_le_mul_left 900 sm) x).trans_lt ok.2.2⟩
  obtain ⟨t,hT,h1,h2⟩:=tail i (by omega) hi
  exact ⟨t,List.mem_cons_of_mem _ hT,h1,h2⟩

theorem doneCover {P:Jet} {H:Equation} {l w start:ℕ} (h:w<start) :
    Cover P H l w start [] := by intro i lo hi;omega

open Koala6993.Middle93 (chargeOff grossH)
def scale : ℕ := ((262144*133741)^2+179506^2-1)/179506^2
def face (a n:ℕ) (s t:ℕ × ℕ) :=
  let x:=max 1 s.1
  let y:=max 1 t.1
  (2*a-1)*(K1.p+1)*max x y+scale*(6*n*x*y+(6*a-7)*(x*t.2+y*s.2))
def Fair (a b o c:ℕ) (ts : List (ℕ × ℕ)) : Prop :=
  if c=0 then ∀ s ∈ ts, ∀ t ∈ ts,
    face a b s t + chargeOff 4193 o + 152700002149680000 ≤ 274740684965377448
  else b≤63 ∧ (∀ t ∈ ts, t.2 ≤ c) ∧ ∀ i : Fin (o+1),
    2149680000 + grossH (b-i.val)*c + chargeOff 4193 i.val +
      152700002149680000 ≤ 274740684965377448
instance (a b o c:ℕ) (ts:List (ℕ × ℕ)) : Decidable (Fair a b o c ts) := by
  unfold Fair
  by_cases h : c=0
  · rw [if_pos h];infer_instance
  · rw [if_neg h];infer_instance

#print axioms step
end
end Research6966.Debit93
