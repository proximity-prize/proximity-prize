import ProximityPrize.SubmissionBinaryLower.GroupOfFourthBundle47
import ProximityPrize.SubmissionBinaryLower.G48NDense
import ProximityPrize.SubmissionBinaryLower.G48NArea
import ProximityPrize.SubmissionBinaryLower.G48NLayer3
import ProximityPrize.SubmissionBinaryLower.G48NLayer8
import ProximityPrize.SubmissionBinaryLower.GInput47
import ProximityPrize.SubmissionBinaryLower.FourthTagPrice48
import ProximityPrize.SubmissionBinaryLower.PackOfFourthCellSums47
import ProximityPrize.SubmissionBinaryLower.FourthAb47
import ProximityPrize.SubmissionBinaryLower.GroupOfNativePlaceBetaNativeBudgets6407
import ProximityPrize.SubmissionBinaryLower.PackOfFourthOverlay47

-- Source unit FourthVariation47.lean
section UnitOfFourthVariation47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

noncomputable def target (D:KerD45Data) (i:I) : Coord L := ⟨stamp i,[y D i]⟩
noncomputable def targets (D:KerD45Data) := (regular D).image (target D)

theorem target_inj (D:KerD45Data) : Function.Injective (target D) :=
    fun i j h=>stamp_inj (congrArg Sigma.fst h)

theorem targets_sub (S:Finset L[X]) (b:Bundle D) :
    targets D ⊆ active (pool D S) b.d := by
  intro k hk
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hk
  exact Finset.mem_sigma.mpr ⟨stamp_mem D S i,((b.cell i).mark hi).1⟩

theorem target_value (b:Bundle D) (P:L[X]) (i:I) (hi:i∈regular D) :
    (70531:ℤ)^2 ≤ value b.d P (target D i)*value b.d P (target D i)+4106200000*(hit D P i:ℤ) := by
  have wh:=((b.cell i).mark hi).2
  have eq : earned P (target D i) ↔ P.eval (x i)=y D i := by
    change keyMatches [y D i] (taylor (x i) P) ↔ _
    simp [keyMatches,coeff_zero_eq_eval_zero,taylor_apply]
  have val : value b.d P (target D i) =
      (if P.eval (x i)=y D i then 100000 else 0)-70531 := by
    change (if earned P (target D i) then (100000:ℤ) else 0)-
      ((b.d (stamp i)).wt [y D i]:ℤ) = _
    rw [eq,wh]
    rfl
  rw [val]
  unfold hit flag
  split_ifs <;> decide

theorem variation47 (b:Bundle D) (ar:Area D) (P:L[X]) (lim:(fits D P).card≤1483000) :
    4000000000000000≤ gram (targets D) (value b.d) P P := by
  have sz := (reg_card ar).1
  have g:=Finset.sum_le_sum (s:=regular D) (target_value b P)
  have hits : (∑i∈regular D,hit D P i) ≤ (fits D P).card := by
    rw [←sumsH]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hits' : (∑i∈regular D,(hit D P i:ℤ))≤1483000 := by
    exact_mod_cast hits.trans lim
  rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,←Finset.mul_sum] at g
  unfold gram targets
  rw [Finset.sum_image (target_inj D).injOn]
  omega

theorem bank_bound47 (b:Bundle D) (ar:Area D) (ct:ChartNative47 D)
    (S:Finset L[X]) (P:L[X]) (m:Member D P) (hp:P∈S) (many:1479061≤(fits D P).card) :
    bank (pool D S) b.d+10000000000*1048575≤200000*gain (pool D S) b.d P+2250000000000 ∧
    hits (pool D S) b.d P≤1848350 := by
  have c:=b.spend S ct
  obtain ⟨g,k⟩:=b.earn S ct P m hp
  obtain ⟨l,r,e,d,ok,_⟩:=ar
  have w:=D.hWF_lo
  norm_num [wY] at w
  unfold R at c
  unfold H at c g k d
  omega

theorem low_list47 (ct:ChartNative47 D) (exc:ExceptionReady47 D) (cap:∀i,D.k i≤3) (ar:Area D)
    (S:Finset L[X]) (valid:∀P∈S,Member D P)
    (many:∀P∈S,1479061≤(fits D P).card) (lim:∀P∈S,(fits D P).card≤1483000) :
    S.card≤90000000000 := by
  obtain ⟨b⟩:=bundle47 ct exc cap
  have c (P:L[X]) (hp:P∈S):=bank_bound47 b ar ct S P (valid P hp) hp (many P hp)
  exact scalar_deck47 (pool D S) b.d S (fun P hp=>(valid P hp).1)
    (fun P hp=>(c P hp).1) (fun P hp=>(c P hp).2)
    (targets D) (targets_sub S b) (Finset.card_image_le.trans (reg_card ar).2)
    (fun P hp=>variation47 b ar P (lim P hp))

end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end UnitOfFourthVariation47

-- Source unit FourthGArea47.lean
section UnitOfFourthGArea47
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1R B6430Wall1Cuts BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
attribute [local irreducible] Ndom
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

open B6407ScaledShearPullback (denominator)
set_option maxHeartbeats 42000000

theorem g_billed48 (unpaid : GInput47 s)
    (tail : 1000000*((D.W_F:ℤ)-5242874)+2417031*(D.n0:ℤ)+1208394*(D.n1:ℤ)-
     1109437*(D.n3:ℤ)-74473*((denominator (D.gj 2)).natDegree:ℤ)+
     23848*(B6407H16Total.nativeExceptional D:ℤ) < 278192000000) :
    D.n0+D.n1≤5000 ∧ D.n3≤4500 ∧ D.n0+D.n1+D.n3+B6407H16Total.nativeExceptional D≤57222 ∧
    3*(325223020740072-1085524375*((D.W_F:ℤ)-5242874)-3104700318*(D.n0:ℤ)-1065256734*(D.n1:ℤ)+
      1302626789*(D.n3:ℤ)+7000000*((B6407H16Total.nativeExceptional D:ℤ)+(D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+8451200000*80)+8451200000*(D.n0:ℤ)≤3*3970000000000 ∧
    8*(325223020740072-1085524375*((D.W_F:ℤ)-5242874)-3104700318*(D.n0:ℤ)-1065256734*(D.n1:ℤ)+
      1302626789*(D.n3:ℤ)+7000000*((B6407H16Total.nativeExceptional D:ℤ)+(D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+8451200000*80)+8451200000*(D.n0:ℤ)≤8*2250000000000 ∧
    ((D.W_F:ℤ)-5242874+4*(B6407H16Total.nativeExceptional D:ℤ)+6*((D.n0:ℤ)+D.n1)≤522700) := by
  obtain ⟨p,q,r,R,T,A,B,input,On,gate,short39,tight42,bad⟩:=unpaid
  by_cases zero : A.secondPhi B = 0
  swap
  · exfalso
    apply bad
    have hComp := native_companion_bound6430 s input.p0 p q r input.qn input.p2 input.q2 input.r2
      On R T input.Tn input.norm A B zero input.width gate short39 input.cap input.primitive
    unfold CrossObjective6430
    exact Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right
      (Or.imp_right (Or.imp_right (Or.imp_right Or.inl)))))) hComp

  have no : ¬ terminalPrices (terminalCoordinates A B r)
      ((denominator (D.gj 2)).natDegree : ℚ) := by
    intro obj
    apply bad
    unfold terminalPrices directObjective leadingObjective evenObjective47 at obj
    simp only [terminalCoordinates] at obj
    unfold CrossObjective6430
    rcases obj with h₁ | h₂ | h₃
    · left
      apply (Int.cast_le (R:=ℚ)).mp
      push_cast at h₁ ⊢
      linarith only [h₁]
    · right; left
      apply (Int.cast_le (R:=ℚ)).mp
      push_cast at h₂ ⊢
      linarith only [h₂]
    · right; right; right; right; right; right; right; right
      apply (Int.cast_le (R:=ℚ)).mp
      push_cast at h₃ ⊢
      linarith only [h₃]

  obtain ⟨core,ar⟩:=core_leading48 input zero short39 tight42 no
  have ta:Core48.tail (terminalCoordinates A B r)
      ((denominator (D.gj 2)).natDegree:ℚ) (B6407H16Total.nativeExceptional D):=by
    refine ⟨by positivity,?_⟩
    have c := Int.cast_lt (R:=ℚ).mpr tail
    simp only [terminalCoordinates]
    push_cast at c ⊢
    exact c
  have lo:=core.Low ar
  have hi:=core.High ar
  have de:=core.Area ar ta
  have db:=core.Dense ar ta
  have l3:=core.Layer3 ar ta
  have l8:=core.Layer8 ar ta
  simp only [terminalCoordinates] at lo hi de l3 l8 db
  refine ⟨by exact_mod_cast lo,by exact_mod_cast hi,by exact_mod_cast de,?_,?_,?_⟩
  · apply (Int.cast_le (R:=ℚ)).mp
    push_cast at l3 ⊢
    linarith only [l3]
  · apply (Int.cast_le (R:=ℚ)).mp
    push_cast at l8 ⊢
    linarith only [l8]

  · apply (Int.cast_le (R:=ℚ)).mp
    push_cast at db ⊢
    linarith only [db]

theorem g_layers_cap48 (unpaid : GInput47 s)
    (tail : 1000000*((D.W_F:ℤ)-5242874)+2417031*(D.n0:ℤ)+1208394*(D.n1:ℤ)-
     1109437*(D.n3:ℤ)-74473*((denominator (D.gj 2)).natDegree:ℤ)+
     23848*(B6407H16Total.nativeExceptional D:ℤ) < 278192000000) :
    D.n0+D.n1≤5000 ∧ D.n3≤4500 ∧ D.n0+D.n1+D.n3+B6407H16Total.nativeExceptional D≤57222 ∧
    3*(325223020740072-1085524375*((D.W_F:ℤ)-5242874)-3104700318*(D.n0:ℤ)-1065256734*(D.n1:ℤ)+
      1302626789*(D.n3:ℤ)+7000000*((B6407H16Total.nativeExceptional D:ℤ)+(D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+8451200000*80)+8451200000*(D.n0:ℤ)≤3*3970000000000 ∧
    8*(325223020740072-1085524375*((D.W_F:ℤ)-5242874)-3104700318*(D.n0:ℤ)-1065256734*(D.n1:ℤ)+
      1302626789*(D.n3:ℤ)+7000000*((B6407H16Total.nativeExceptional D:ℤ)+(D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+8451200000*80)+8451200000*(D.n0:ℤ)≤8*2250000000000 := by
  obtain ⟨l,h,d,aa,b,_⟩:=g_billed48 unpaid tail
  exact ⟨l,h,d,aa,b⟩

theorem g_area_cap47 (unpaid : GInput47 s)
    (tail : 1000000*((D.W_F:ℤ)-5242874)+2417031*(D.n0:ℤ)+1208394*(D.n1:ℤ)-
     1109437*(D.n3:ℤ)-74473*((denominator (D.gj 2)).natDegree:ℤ)+
     23848*(B6407H16Total.nativeExceptional D:ℤ) < 278192000000) :
    D.n0+D.n1+D.n3+B6407H16Total.nativeExceptional D≤57222 ∧
    325223020740072-1085524375*((D.W_F:ℤ)-5242874)-3104700318*(D.n0:ℤ)-1065256734*(D.n1:ℤ)+
      1302626789*(D.n3:ℤ)+7000000*((B6407H16Total.nativeExceptional D:ℤ)+(D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+8451200000*80≤2250000000000 ∧
    ((D.W_F:ℤ)-5242874+4*(B6407H16Total.nativeExceptional D:ℤ)+6*((D.n0:ℤ)+D.n1)≤522700) := by
  obtain ⟨_,_,cap,_,l8,db⟩:=g_billed48 unpaid tail
  exact ⟨cap,by omega,db⟩

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end UnitOfFourthGArea47

-- Source unit FourthArea47.lean
section UnitOfFourthArea47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

open B6407NativePlace B6407NativePlace.Fourth47 B6407H16Total

theorem err_eq (D:KerD45Data) : err D=nativeExceptional D := by
  unfold nativeExceptional
  rw [←nativeExceptionalTwoSites_fibre]
  unfold nativeExceptionalTwoSites err exceptional
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  have ea : a D i=0 ↔ (D.gj 2).eval (BinaryIRSProfile.domain i)=0 :=
    (map_eq_zero_iff ι ι.injective)
  simp only [flag,ea]

theorem err_le (D:KerD45Data) : err D ≤ (tags47 D).card := by
  rw [err_eq]
  unfold nativeExceptional
  rw [←nativeExceptionalTwoSites_fibre]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨_,two,no⟩:=Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,two.ge,no⟩

theorem Area.g47 {s:KerD45Syzygy D} (unpaid:GInput47 s)
    (tail : 1000000*((D.W_F:ℤ)-5242874)+2417031*(D.n0:ℤ)+1208394*(D.n1:ℤ)-
     1109437*(D.n3:ℤ)-74473*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+
     23848*(B6407H16Total.nativeExceptional D:ℤ) < 278192000000) : Area D := by
  obtain ⟨u,l,r,_⟩:=unpaid.bound
  obtain ⟨en,ee,db⟩:=AlphaTerminalLog6430.g_area_cap47 unpaid tail
  rw [←err_eq] at en ee db
  exact ⟨l,r,en,by unfold H;omega,ee,by unfold H;omega⟩

private theorem ab_bound (t n m r e:ℤ)
    (pn:0≤ n) (pm:0≤ m) (pr:0≤ r) (pe:e≤35600)
    (big:2097163+11*r≤7*t+8*(n+m)) (cnt:n+m≤5231) :
    325223020740072-1085524375*t-3104700318*n-1065256734*m+
      1302626789*r+7000000*(e+n+m+r)+8451200000*80 ≤ 2250000000000 := by
  linarith

theorem Area.ab47 {s:KerD45Syzygy D} (unpaid:AbInput47 s) : Area D := by
  obtain ⟨u,l,r,_⟩:=unpaid.narrow
  have price := unpaid.tag_cap
  obtain ⟨_,_,_,high,_,_,small⟩:=unpaid
  have en := err_le D
  have lo := D.hWF_lo
  unfold cost at high
  norm_num [wY] at high lo
  refine ⟨by omega,by omega,by omega,by unfold H;omega,?_,by unfold H;omega⟩
  apply ab_bound _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end UnitOfFourthArea47

-- Source unit FourthScalarReady47.lean
section UnitOfFourthScalarReady47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401ContactKerD B6401KerDOrders B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5600
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X

variable {D:KerD45Data}

theorem scalarReady47 (ct:ChartNative47 D) (exc:ExceptionReady47 D) (kcap:∀i,D.k i≤3) (ar:Area D)
    (S:Finset (L[X])) (deg:∀P∈S,P.natDegree≤1048575)
    (graph:∀P∈S,(f D).eval P=(h D).eval P*P.derivative)
    (hn:∀P∈S,(h D).eval P≠0)
    (many:∀P∈S,1479061≤(Finset.univ.filter fun i=>P.eval (x i)=y D i).card) :
    S.card≤90000010000 := by
  let T:=S.filter fun P=>(fits D P).card≤1483000
  have sm : T.card≤90000000000 := by
    have ts : T⊆S:=Finset.filter_subset _ _
    exact low_list47 ct exc kcap ar T
      (fun P hp=>⟨deg _ (ts hp),hn _ (ts hp),graph _ (ts hp)⟩)
      (fun P hp=>many _ (ts hp)) (fun _ hp=>(Finset.mem_filter.mp hp).2)
  have hi : (S \ T).card≤3402 := by
    apply high_list47 D
    · exact fun P hp=>deg P (Finset.mem_sdiff.mp hp).1
    intro P hp
    obtain ⟨ps,pt⟩:=Finset.mem_sdiff.mp hp
    exact (lt_of_not_ge (fun h=>pt (Finset.mem_filter.mpr ⟨ps,h⟩))).le
  have cnt:S.card≤(S \ T).card+T.card:=Finset.card_le_card_sdiff_add_card
  omega

theorem scalarKReady47 (ct:ChartNative47 D) (exc:ExceptionReady47 D) (kcap:∀i,D.k i≤3) (ar:Area D)
    (S:Finset (K[X])) (deg:∀P∈S,P.natDegree≤1048575)
    (graph:∀P∈S,D.f0.eval P=D.f1.eval P*P.derivative)
    (hn:∀P∈S,D.f1.eval P≠0)
    (many:∀P∈S,1479061≤(Finset.univ.filter fun i=>P.eval (BinaryIRSProfile.domain i)=D.y i).card) :
    S.card≤90000010000 := by
  let j := mapRingHom ι
  have J : Function.Injective j := Polynomial.map_injective ι ι.injective
  rw [←Finset.card_image_of_injective S J]
  apply scalarReady47 ct exc kcap ar
  · intro P hp
    obtain ⟨p,hs,rfl⟩:=Finset.mem_image.mp hp
    exact natDegree_map_le.trans (deg p hs)
  · intro P hp
    obtain ⟨p,hs,rfl⟩:=Finset.mem_image.mp hp
    change (D.f0.map j).eval (j p)=(D.f1.map j).eval (j p)*(p.map ι).derivative
    rw [eval_map_apply,eval_map_apply,graph p hs,map_mul,derivative_map]
    rfl
  · intro P hp
    obtain ⟨p,hs,rfl⟩:=Finset.mem_image.mp hp
    change (D.f1.map j).eval (j p)≠0
    rw [eval_map_apply]
    exact (map_ne_zero_iff j J).mpr (hn p hs)
  · intro P hp
    obtain ⟨p,hs,rfl⟩:=Finset.mem_image.mp hp
    apply (many p hs).trans
    apply Finset.card_le_card
    intro i hi
    obtain ⟨ui,e⟩:=Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨ui,?_⟩
    change (p.map ι).eval (ι (BinaryIRSProfile.domain i))=ι (D.y i)
    rw [eval_map_apply,e]

end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end UnitOfFourthScalarReady47

-- Source unit FourthExpTree47.lean
section UnitOfFourthExpTree47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6300
local notation (priority := high) "X" => Polynomial.X

variable {L:Type*} [Field L] [CharP L 2]

noncomputable section
namespace Exception47

structure Trunk (B:ℕ) (p q:BiPoly L) (m n:ℕ) where
  kids : List (JetTree L[X] B)
  mass : (kids.map JetTree.mass).sum≤ n
  adm : JetTree.admissible (evalRingHom 0:L[X]→+*L) (h:=B+1) (0,m,kids)
  left : JetTree.satisfies (X:L[X]) (h:=B+1) (0,m,kids) p
  right : JetTree.satisfies (X:L[X]) (h:=B+1) (0,m,kids) q
  pay : ∀P:L[X],P.eval 0=0→ p.eval P≠0→ commonEvalOrder p q P≤ B →
    JetTree.reward (h:=B+1) (0,m,kids) P=commonEvalOrder p q P

theorem shift00 (a:BiPoly L) : shiftBi 0 0 a=a := by
  have z : compRingHom (C (0:L)+X)=RingHom.id (L[X]) := by
    apply RingHom.ext
    intro b
    change b.comp (C (0:L)+X)=b
    simp
  unfold shiftBi
  rw [z,Polynomial.map_id]
  simp

theorem trunk (B:ℕ) {p q V W:BiPoly L} {m n:ℕ} (hm:0< m) (hn:n≤ m)
    (v : blow p=C (X:L[X])^m*V) (w : blow q=C (X:L[X])^m*W)
    (vn:V≠0) (wn:W≠0)
    (reg:(residue V≠0 ∧ (residue V).natDegree≤ n)∨(residue W≠0 ∧ (residue W).natDegree≤ n)) :
    Nonempty (Trunk B p q m n) := by
  let e:=(extractForestRoots B V W n vn wn reg).core
  refine ⟨⟨e.trees,e.mass,⟨hm,e.mass.trans hn,e.distinct,e.admissible⟩,
    ⟨V,?_,e.left⟩,⟨W,?_,e.right⟩,?_⟩⟩
  · rw [map_zero,zero_add,C_pow];exact v
  · rw [map_zero,zero_add,C_pow];exact w
  intro P hit pn le
  have r:=sectionTail_eq P
  rw [hit] at r
  have eq:=evaluation_order_step p q V W P (sectionTail P) m 0 r pn
    (by rw [shift00];exact v) (by rw [shift00];exact w)
  change (if (0:L[X]).eval 0=P.eval 0 then
    m+(e.trees.map (fun t=>t.reward (sectionTail P))).sum else 0)=_
  rw [if_pos (by simp [hit]),e.earns _ eq.1 (by have :=eq.2;omega)]
  exact eq.2.symm

namespace Trunk
variable {B m n:ℕ} {p q:BiPoly L} (t:Trunk B p q m n)

def tree : JetTree L[X] (B+1) := (0,m,t.kids)

theorem cc : t.tree.center.eval 0=0 := eval_zero

theorem raw :
    ∃ d:Deck L, d.cost=9425^2*t.tree.squareMass ∧
    (∀P:L[X], d.reward P=9425*t.tree.reward P ∧ d.count P ≤ t.tree.reward P) ∧
    (∀k,k∈d.keys → ∃r,k=0::r) ∧ (∀k,k∈d.keys → ∃v,(k,v)∈t.tree.entries ∧ d.wt k=9425*v) ∧
    [0]∈d.keys ∧ d.wt [0]=9425*m := by
  obtain ⟨d,c,r,key,wt⟩ := raw_deck47 t.tree.entries (t.tree.entries_distinct t.adm)
    (t.tree.entries_pos t.adm) t.tree.entries_nonempty_key
  have head : ([0],m)∈t.tree.entries := by simp [tree,JetTree.entries]
  refine ⟨d,?_,?_,?_,?_,(key _).mpr ⟨m,head⟩,wt _ head⟩
  · exact c.trans (congrArg (fun x=>9425^2*x) t.tree.entries_squareMass)
  · intro P
    exact (by simpa only [eventReward,t.tree.entries_reward] using r P)
  · intro k hk
    obtain ⟨v,hv⟩:=(key _).mp hk
    obtain ⟨r,e⟩:=t.tree.entries_head _ hv
    exact ⟨r,by simpa only [t.cc] using e⟩
  intro k hk
  obtain ⟨v,hv⟩:=(key _).mp hk
  exact ⟨v,hv,wt _ hv⟩
end Trunk

end Exception47

end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthExpTree47

-- Source unit FourthExpBudget47.lean
section UnitOfFourthExpBudget47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6300
local notation (priority := high) "X" => Polynomial.X

variable {L:Type*} [Field L] [CharP L 2]

noncomputable section
namespace Exception47

structure Pack (B:ℕ) (p q:BiPoly L) where
  ts : List (JetTree L[X] (B+1))
  adm : ∀t∈ts,t.admissible (evalRingHom 0:L[X]→+*L)
  dist : ts.Pairwise (fun t u=>t.center.eval 0≠u.center.eval 0)
  left : ∀t∈ts,t.satisfies (X:L[X]) p
  right : ∀t∈ts,t.satisfies (X:L[X]) q
  off : ∀t∈ts,t.center.eval 0≠0
namespace Pack
variable {B:ℕ} {p q:BiPoly L}
def nil (B:ℕ) (p q:BiPoly L) : Pack B p q :=
  ⟨[],by simp,by simp,by simp,by simp,by simp⟩
def one {t:JetTree L[X] (B+1)}
    (ad:t.admissible (evalRingHom 0:L[X]→+*L))
    (l:t.satisfies (X:L[X]) p) (r:t.satisfies (X:L[X]) q) (ne:t.center.eval 0≠0) :
    Pack B p q := ⟨[t],by simpa,by simp,by simpa,by simpa,by simpa⟩
def mass (a:Pack B p q) := (a.ts.map JetTree.mass).sum
def sq (a:Pack B p q) := (a.ts.map JetTree.squareMass).sum
end Pack

namespace Trunk
variable {B m n:ℕ} {p q:BiPoly L} (t:Trunk B p q m n)
theorem budget [Infinite L] (a:Pack B p q) (d e:ℕ)
    (dp:0< d) (ep:0< e) (pd:p.natDegree≤ d) (qd:q.natDegree≤ e)
    (rn:resultant p q d e≠0)
    (cap:(residue p≠0 ∧ m+a.mass≤ d)∨ (residue q≠0 ∧ m+a.mass≤ e)) :
    t.tree.squareMass+a.sq≤ rootMultiplicity 0 (resultant p q d e) := by
  let ts:=t.tree::a.ts
  have ad : ∀v∈ts,v.admissible (evalRingHom 0:L[X]→+*L) :=
    List.forall_mem_cons.mpr ⟨t.adm,a.adm⟩
  have dist : ts.Pairwise (fun v u=>v.center.eval 0≠u.center.eval 0) :=
    List.pairwise_cons.mpr ⟨fun v hv=>by rw [t.cc];exact (a.off v hv).symm,a.dist⟩
  have ls : ∀v∈ts,v.satisfies (X:L[X]) p := List.forall_mem_cons.mpr ⟨t.left,a.left⟩
  have rs : ∀v∈ts,v.satisfies (X:L[X]) q := List.forall_mem_cons.mpr ⟨t.right,a.right⟩
  have site (s : L[X]) (ne : s≠0) : ∃ c,s.eval c≠0 := by
    by_contra! all
    exact ne (zero_of_eval_zero _ all)
  rw [le_rootMultiplicity_iff rn,map_zero,sub_zero]
  rcases cap with ⟨pn,c⟩|⟨qn,c⟩
  · have nz:q≠0 := by intro h;apply rn;rw [h,resultant_zero_right];simp [ne_of_gt dp]
    obtain ⟨x,xx⟩:=site _ pn
    have r:=localForest_resultant_budget_left (d:=e) (e:=d) ts ad dist c rs ls ep dp qd pd nz x xx
    rw [resultant_comm q p] at r
    exact (IsUnit.dvd_mul_left (isUnit_one.neg.pow _)).mp r
  · have nz:p≠0 := by intro h;apply rn;rw [h,resultant_zero_left];simp [ne_of_gt ep]
    obtain ⟨x,xx⟩:=site _ qn
    exact localForest_resultant_budget_left (d:=d) (e:=e) ts ad dist c ls rs dp ep pd qd nz x xx

theorem absent (P:L[X]) (h:P.eval 0≠0) : t.tree.reward P=0 := by
  change (if (0:L[X]).eval 0=P.eval 0 then m+(t.kids.map (fun v=>v.reward (sectionTail P))).sum else 0)=0
  exact if_neg (by rw [eval_zero];exact h.symm)
end Trunk

end Exception47

end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthExpBudget47

-- Source unit FourthExpTower47.lean
section UnitOfFourthExpTower47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6300
local notation (priority := high) "X" => Polynomial.X

variable {L:Type*} [Field L] [CharP L 2]

noncomputable section
namespace Exception47

set_option maxHeartbeats 260000
def Meets (P:L[X]) (m:ℕ) (p:BiPoly L) :=
  ∃U V:BiPoly L,p=(X-C P)^2*U+C ((X:L[X])^m)*V

theorem meets {P:L[X]} {m:ℕ} (p:BiPoly L)
    (e:X^m∣p.eval P) (d:X^m∣p.derivative.eval P) : Meets P m p := by
  obtain ⟨U,eu⟩:=X_sub_C_dvd_sub_C_eval (p:=p) (a:=P)
  have he:=congrArg (fun q:BiPoly L=>q.derivative.eval P) eu
  simp only [derivative_sub,derivative_C,sub_zero,derivative_mul,derivative_X,one_mul,
    eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero] at he
  obtain ⟨V,ev⟩:=X_sub_C_dvd_sub_C_eval (p:=U) (a:=P)
  obtain ⟨a,ea⟩:=e
  rw [he] at d
  obtain ⟨b,eb⟩:=d
  rw [ea,map_mul] at eu
  rw [eb,map_mul] at ev
  exact ⟨V,C a+(X-C P)*C b,by linear_combination eu+(X-C P)*ev⟩

theorem Meets.step {P:L[X]} {m:ℕ} {p:BiPoly L} (h:Meets P (m+2) p) :
    ∃q:BiPoly L,p.comp (C P+C X*X)=C ((X:L[X])^2)*q ∧ Meets 0 m q := by
  obtain ⟨U,V,rfl⟩:=h
  let z : BiPoly L:=C P+C X*X
  refine ⟨X^2*U.comp z+C ((X:L[X])^m)*V.comp z,?_,U.comp z,V.comp z,by simp⟩
  rw [add_comp,mul_comp,mul_comp,pow_comp,sub_comp,X_comp,C_comp,C_comp,pow_add,map_mul]
  unfold z
  simp only [map_pow]
  ring

theorem Meets.small {P:L[X]} {m:ℕ} {p:BiPoly L} (h:Meets P m p) (le:m≤2) :
    C ((X:L[X])^m)∣p.comp (C P+C X*X) := by
  obtain ⟨U,V,rfl⟩:=h
  rw [add_comp,mul_comp,mul_comp,pow_comp,sub_comp,X_comp,C_comp,C_comp,
    add_sub_cancel_left,mul_pow,←C_pow]
  have dv:C ((X:L[X])^m)∣(C ((X:L[X])^2):BiPoly L) := by
    rw [map_pow,map_pow];exact pow_dvd_pow _ le
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dv _) _) (dvd_mul_right _ _)

theorem tower (B:ℕ) (P:L[X]) (m:ℕ) (pos:0< m) (le:m≤2*(B+1)) :
    ∃t:JetTree L[X] B,t.center=P ∧ t.mass≤2 ∧
      t.squareMass+m%2=2*m ∧ t.admissible (evalRingHom 0:L[X]→+*L) ∧
      ∀ p:BiPoly L,Meets P m p→ t.satisfies X p := by
  induction B generalizing P m with
  | zero =>
    refine ⟨(P,m),rfl,le,?_,pos,?_⟩
    · change m^2+_=_
      interval_cases m <;> decide
    · intro p h
      change C ((X:L[X])^m)∣p.comp (C P+C ((X:L[X])^1)*X)
      rw [pow_one]
      exact h.small le
  | succ B ih =>
    by_cases sm:m≤2
    · refine ⟨(P,m,[]),rfl,sm,?_,⟨pos,by simp,by simp,by simp⟩,?_⟩
      · change m^2+0+_=_
        interval_cases m <;> decide
      intro p h
      obtain ⟨q,x⟩:=h.small sm
      exact ⟨q,x,by simp⟩
    obtain ⟨n,rfl⟩:∃n,m=n+2 := ⟨m-2,by omega⟩
    obtain ⟨t,c,d,s,a,r⟩:=ih 0 n (by omega) (by omega)
    refine ⟨(P,2,[t]),rfl,le_rfl,?_,⟨by exact (by decide : 0<2),by simpa using d,by simp,by simpa using a⟩,?_⟩
    · change 2^2+(t.squareMass+0)+_=_
      omega
    intro p h
    obtain ⟨q,x,l⟩:=h.step
    exact ⟨q,x,by simpa using r q l⟩

end Exception47

end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthExpTower47

-- Source unit FourthExpRope47.lean
section UnitOfFourthExpRope47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6300
local notation (priority := high) "X" => Polynomial.X

variable {L:Type*} [Field L] [CharP L 2]

noncomputable section
namespace Exception47

def key (P:L[X]) (n:ℕ) := List.ofFn (fun j:Fin n=>P.coeff j.val)

theorem key_len (P:L[X]) (n:ℕ) : (key P n).length=n := by simp [key]

theorem key_iff (P Q:L[X]) (n:ℕ) :
    keyMatches (key P n) Q ↔ X^n∣Q-P := by
  rw [X_pow_dvd_iff]
  constructor
  · intro h j hj
    rw [coeff_sub,sub_eq_zero]
    simpa [key] using h ⟨j,by rw [key_len];exact hj⟩
  intro h i
  have e:=h i.val (by simpa only [key_len] using i.isLt)
  rw [coeff_sub,sub_eq_zero] at e
  exact e.trans (List.get_ofFn (fun j:Fin n=>P.coeff j.val) i).symm

theorem rope (P:L[X]) (n:ℕ) :
    ∃E:List (Event L), E.Pairwise (fun a b=>a.1≠b.1) ∧
    (∀e∈E,0< e.2 ∧ ∃j,0< j ∧ j≤(n+1)/2 ∧ e.1=key P j) ∧
    eventCost E+n%2=2*n ∧
    (∀Q:L[X],X^((n+1)/2)∣Q-P→ eventReward E Q=n) ∧
    (∀Q:L[X],Q.eval 0≠P.eval 0→ eventReward E Q=0) := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨[],by simp [eventCost,eventReward]⟩
  | one =>
    refine ⟨[(key P 1,1)],by simp,?_,rfl,?_,?_⟩
    · intro e he
      obtain rfl:=List.mem_singleton.mp he
      exact ⟨by simp,1,by decide,by decide,rfl⟩
    · intro Q h
      simp only [eventReward,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
        if_pos ((key_iff P Q 1).mpr h)]
    intro Q h
    have ne:¬keyMatches (key P 1) Q := by
      rw [key_iff,pow_one,X_dvd_iff,coeff_sub,coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero]
      exact sub_ne_zero.mpr h
    simp [eventReward,ne]
  | more n ih _ =>
    obtain ⟨E,m,keys,c,r,z⟩:=ih
    let j:ℕ:=(n+2+1)/2
    have jp:0< j := by unfold j;omega
    refine ⟨(key P j,2)::E,List.pairwise_cons.mpr ⟨?_,m⟩,?_,?_,?_,?_⟩
    · intro e he eq
      obtain ⟨_,i,_,le,v⟩:=keys _ he
      change key P j=e.1 at eq
      have u:=congrArg List.length (eq.trans v)
      rw [key_len,key_len] at u
      unfold j at u;omega
    · intro e he
      rcases List.mem_cons.mp he with rfl|ee
      · exact ⟨by simp,j,jp,le_rfl,rfl⟩
      obtain ⟨p,i,h,l,v⟩:=keys _ ee
      exact ⟨p,i,h,by omega,v⟩
    · change 2^2+eventCost E+_=_
      omega
    · intro Q h
      have v:X^((n+1)/2)∣Q-P:=(pow_dvd_pow _ (show (n+1)/2≤ j by unfold j;omega)).trans h
      change (if keyMatches (key P j) Q then 2 else 0)+eventReward E Q=_
      rw [if_pos ((key_iff P Q j).mpr h),r _ v]
      omega
    intro Q h
    have d:¬keyMatches (key P j) Q := by
      rw [key_iff]
      intro e
      have a: X∣Q-P := (dvd_pow_self _ jp.ne').trans e
      rw [X_dvd_iff,coeff_sub,coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero] at a
      exact sub_ne_zero.mpr h a
    change (if keyMatches (key P j) Q then 2 else 0)+eventReward E Q=_
    rw [if_neg d,z Q h,zero_add]

theorem rope_deck (P:L[X]) (n:ℕ) :
    ∃d:Deck L,d.cost+9425^2*(n%2)=9425^2*(2*n) ∧
    (∀k∈d.keys,∃r,k=P.eval 0::r) ∧
    (∀Q:L[X],X^((n+1)/2)∣Q-P→ d.reward Q=9425*n ∧ d.count Q≤ n) ∧
    (∀Q:L[X],Q.eval 0≠P.eval 0→ d.reward Q=0 ∧ d.count Q=0) := by
  obtain ⟨E,pr,k,c,r,z⟩:=rope P n
  have ne (e:Event L) (he:e∈E) : e.1≠[] := by
    obtain ⟨_,i,h,_,v⟩:=k _ he
    intro x
    have := congrArg List.length (x.symm.trans v)
    rw [key_len,List.length_nil] at this
    omega
  obtain ⟨d,cost,eq,keys,_⟩:=raw_deck47 E pr (fun e h=>(k e h).1) ne
  refine ⟨d,by rw [cost,←mul_add,c],?_,?_,?_⟩
  · intro j hj
    obtain ⟨s,hs⟩:=(keys j).mp hj
    obtain ⟨_,i,h,_,v⟩:=k _ hs
    change j=key P i at v
    obtain ⟨i,rfl⟩:=Nat.exists_eq_succ_of_ne_zero h.ne'
    rw [v,key,List.ofFn_succ]
    rw [Fin.val_zero,coeff_zero_eq_eval_zero]
    exact ⟨_,rfl⟩
  · intro Q h
    simpa [r _ h] using eq Q
  intro Q h
  obtain ⟨x,y⟩:=eq Q
  rw [z Q h] at x y
  exact ⟨by simpa using x,by omega⟩

end Exception47

end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthExpRope47

-- Source unit FourthExpSite47.lean
section UnitOfFourthExpSite47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6300
local notation (priority := high) "X" => Polynomial.X

variable {L:Type*} [Field L] [CharP L 2]

noncomputable section
namespace Exception47

structure Site (f h:BiPoly L) where
  a : L[X]
  b : L[X]
  c : L[X]
  d : L[X]
  e : L[X]
  g : L[X]
  hd : h.natDegree=4
  fd : f.natDegree≤5
  hh : h=C (X*a)*X^4+C (X*b)*X^2+C (X^3*c)
  ff : f=C (X*a).derivative*X^5+C d*X^4+C (X*b).derivative*X^3+
    C (X^2*e)*X^2+C (X^3*c).derivative*X+C (X^4*g)
  dd : d.derivative=0
  fr : residue f≠0
  rn : resultant f h 5 4≠0
  ex : ¬OrdinaryOrder f 5 ∨ ¬OrdinaryOrder h 5

theorem site (f h:BiPoly L) (fc:f.natDegree≤5) (hc:h.natDegree=4) (rn:resultant f h 5 4≠0)
    (hr:residue h=0) (fr:residue f≠0)
    (fo:OrdinaryOrder f 3) (ho:OrdinaryOrder h 3)
    (ko:OrdinaryOrder (corrected f h) 5)
    (ex:¬OrdinaryOrder f 5 ∨ ¬OrdinaryOrder h 5)
    (he:∀j,j%2=1→ h.coeff j=0)
    (fe:∀j,f.coeff (2*j+1)=(h.coeff (2*j)).derivative)
    (ec:∀j,(f.coeff (2*j)).derivative=0) :
    Nonempty (Site f h) := by
  obtain ⟨a,ha⟩:X∣h.coeff 4 := by
    have q:=congrArg (fun p:L[X]=>p.coeff 4) hr
    simp only [residue,coeff_map,coe_evalRingHom,coeff_zero] at q
    exact X_dvd_iff.mpr (by rw [coeff_zero_eq_eval_zero];exact q)
  obtain ⟨b,hb⟩:X∣h.coeff 2 := X_dvd_iff.mpr (ho 0 2 (by decide))
  obtain ⟨c,hc0⟩:X^3∣h.coeff 0 := X_pow_dvd_iff.mpr fun i hi=>ho i 0 (by omega)
  obtain ⟨e,he2⟩:X^2∣f.coeff 2 := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    have k:=ko (i+1) 2 (by omega)
    rw [corrected,coeff_add,coeff_C_mul,coeff_X_mul,he 1 (by decide),add_zero,
       coeff_X_mul] at k
    exact k
  obtain ⟨g,hg⟩:X^4∣f.coeff 0 := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    have k:=ko (i+1) 0 (by omega)
    rw [corrected,coeff_add,coeff_C_mul,coeff_X_mul_zero,add_zero,coeff_X_mul] at k
    exact k
  refine ⟨⟨a,b,c,f.coeff 4,e,g,hc,fc,?_,?_,ec 2,fr,rn,ex⟩⟩
  · apply Polynomial.ext
    intro j
    rw [coeff_add,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,coeff_C]
    by_cases h4:j≤4
    · interval_cases j <;> norm_num [ha,hb,hc0,he 1 (by decide),he 3 (by decide)]
    rw [coeff_eq_zero_of_natDegree_lt (by omega : h.natDegree< j)]
    split_ifs <;> first | omega | simp
  apply Polynomial.ext
  intro j
  rw [coeff_add,coeff_add,coeff_add,coeff_add,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow,
      coeff_C_mul_X_pow,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C]
  have F1:f.coeff 1=(X^3*c).derivative := (fe 0).trans (congrArg derivative hc0)
  have F3:f.coeff 3=(X*b).derivative := (fe 1).trans (congrArg derivative hb)
  have F5:f.coeff 5=(X*a).derivative := (fe 2).trans (congrArg derivative ha)
  by_cases h5:j≤5
  · interval_cases j <;> norm_num [ha,hb,hc0,hg,he2,F1,F3,F5,coeff_C]
  rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree< j)]
  simp [show 1≠j by omega,show j≠0 by omega,show j≠2 by omega,show j≠3 by omega,
    show j≠4 by omega,show j≠5 by omega]

end Exception47

end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthExpSite47

-- Source unit FourthExpFactor47.lean
section UnitOfFourthExpFactor47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6300
local notation (priority := high) "X" => Polynomial.X

variable {L:Type*} [Field L] [CharP L 2]

noncomputable section
namespace Exception47

theorem derivative_square (u:L[X]) : derivative (u^2)=0 := by
  rw [sq,derivative_mul,mul_comm u,CharTwo.add_self_eq_zero]
theorem derivative_fourth (u:L[X]) : derivative (u^4)=0 := by
  rw [show (4:ℕ)=2*2 from rfl,pow_mul,derivative_square]
def ord (P:L[X]) := rootMultiplicity 0 P

theorem ord_iff {p:L[X]} (pn:p≠0) (n:ℕ) : n≤ ord p ↔ X^n∣p := by
  rw [ord,le_rootMultiplicity_iff pn,map_zero,sub_zero]

theorem ord_mul {p q:L[X]} (pn:p≠0) (qn:q≠0) : ord (p*q)=ord p+ord q :=
  rootMultiplicity_mul (mul_ne_zero pn qn)

theorem ord_X : ord (X:L[X])=1 := by simpa [ord] using (rootMultiplicity_X_sub_C_self (x:=(0:L)))
theorem ord_unit {p:L[X]} (h:p.eval 0≠0) : ord p=0 := by
  by_contra x
  have n:p≠0 := by intro e;rw [e,eval_zero] at h;contradiction
  have d:= (ord_iff n 1).mp (by omega)
  rw [pow_one,X_dvd_iff,coeff_zero_eq_eval_zero] at d
  exact h d

theorem ord_pow {p:L[X]} (pn:p≠0) (n:ℕ) : ord (p^n)=n*ord p :=
  by
    induction n with
    | zero => simp [ord]
    | succ n ih => rw [pow_succ,ord_mul (pow_ne_zero _ pn) pn,ih,Nat.succ_mul]

structure Sol (B:ℕ) (f h:BiPoly L) (P:L[X]) : Prop where
  hn : h.eval P≠0
  contact : f.eval P=h.eval P*P.derivative
  cap : ord (h.eval P)≤ B

namespace Site
variable {f h:BiPoly L} (s:Site f h)

def A : BiPoly L := C s.a*X^4+C s.b*X^2+C (X^2*s.c)
def Kb : BiPoly L := f+X*s.A

theorem hA : h=C (X:L[X])*s.A := by
  refine s.hh.trans ?_
  rw [A]
  simp only [map_mul,map_pow]
  ring

include s in
theorem hr : residue h=0 := by
  rw [s.hA,residue,Polynomial.map_mul,Polynomial.map_C]
  simp

theorem an : s.a≠0 := by
  intro e
  have h4:=s.hh
  have h0:=congrArg (fun p:BiPoly L=>p.coeff 4) h4
  have n := s.hd
  have nz:h≠0 := by intro z;rw [z,natDegree_zero] at n;contradiction
  simp only [coeff_add,coeff_C_mul_X_pow,coeff_C,e] at h0
  apply leadingCoeff_ne_zero.mpr nz
  rw [leadingCoeff,n]
  simpa using h0

theorem Adeg : s.A.natDegree=4 := by
  have a:=s.hd
  have ne:s.A≠0 := by intro e;rw [s.hA,e,mul_zero,natDegree_zero] at a;contradiction
  rw [s.hA,natDegree_mul (C_ne_zero.mpr X_ne_zero) ne,natDegree_C,zero_add] at a
  exact a

theorem kd : s.Kb.natDegree≤5 := by
  apply (natDegree_add_le _ _).trans
  exact max_le s.fd (natDegree_mul_le.trans (by rw [natDegree_X,s.Adeg]))

theorem explicit :
    s.Kb = C (X*s.a.derivative)*X^5+C s.d*X^4+C (X*s.b.derivative)*X^3+
      C (X^2*s.e)*X^2+C (X^3*s.c.derivative)*X+C (X^4*s.g) := by
  refine (congrArg (fun u:BiPoly L=>u+X*s.A) s.ff).trans ?_
  dsimp only [A]
  have d : ((X:L[X])^3*s.c).derivative=X^2*s.c+X^3*s.c.derivative := by
    rw [show (X:L[X])^3=X^2*X by ring,derivative_mul,derivative_mul,derivative_square,
      zero_mul,zero_add,derivative_X,mul_one]
  rw [d,derivative_mul,derivative_mul,derivative_X,one_mul,one_mul]
  simp only [map_add,map_mul,map_pow]
  linear_combination X*(C s.a*X^4+C s.b*X^2+(C (X:L[X]))^2*C s.c)*
    CharTwo.two_eq_zero (R:=BiPoly L)

theorem correction : corrected f h=C (X:L[X])*s.Kb := by
  refine (congrArg (fun u:BiPoly L=>C X*f+X*u) s.hA).trans ?_
  dsimp only [Kb];ring

theorem res_k : resultant s.A s.Kb 4 5=resultant s.A f 4 5 := by
  rw [Kb,mul_comm X s.A,resultant_add_mul_right _ _ _ _ _ (by simp) s.Adeg.le]

theorem res_kh : resultant h s.Kb 4 5=resultant f h 5 4 := by
  refine (congrArg (fun z:BiPoly L=>resultant z s.Kb 4 5) s.hA).trans ?_
  rw [resultant_C_mul_left,s.res_k,←resultant_C_mul_left]
  exact (congrArg (fun z:BiPoly L=>resultant z f 4 5) s.hA.symm).trans
    (by simpa [CharTwo.neg_eq] using resultant_comm h f 4 5)

theorem res_A : (X:L[X])^5*resultant s.A s.Kb 4 5=resultant f h 5 4 := by
  have e:=(congrArg (fun z:BiPoly L=>resultant z s.Kb 4 5) s.hA.symm).trans s.res_kh
  rwa [resultant_C_mul_left] at e

end Site

end Exception47

end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthExpFactor47

-- Source unit FourthExpBlow47.lean
section UnitOfFourthExpBlow47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6300
local notation (priority := high) "X" => Polynomial.X

variable {L:Type*} [Field L] [CharP L 2]

noncomputable section
namespace Exception47

namespace Site
variable {f h:BiPoly L} (s:Site f h)

def V : BiPoly L := C (X^2*s.a)*X^4+C s.b*X^2+C s.c
def W : BiPoly L := C (X^2*s.a.derivative)*X^5+C s.d*X^4+C s.b.derivative*X^3+
   C s.e*X^2+C s.c.derivative*X+C s.g

theorem Vb : blow s.A=C (X:L[X])^2*s.V := by
  simp only [A,V,blow,coe_compRingHom,mul_comp,add_comp,pow_comp,C_comp,X_comp,map_mul,map_pow]
  ring

theorem Wb : blow s.Kb=C (X:L[X])^4*s.W := by
  rw [s.explicit]
  simp only [W,blow,coe_compRingHom,mul_comp,add_comp,pow_comp,C_comp,X_comp,map_mul,map_pow]
  ring

theorem V0 : residue s.V=C (s.b.eval 0)*X^2+C (s.c.eval 0) := by
  simp [V,residue]

theorem W0 : residue s.W=C (s.d.eval 0)*X^4+C (s.b.derivative.eval 0)*X^3+
    C (s.e.eval 0)*X^2+C (s.c.derivative.eval 0)*X+C (s.g.eval 0) := by
  simp [W,residue]

theorem hb : blow h=C (X:L[X])^3*s.V := by
  have e:=congrArg blow s.hA
  rw [e,map_mul,s.Vb]
  have z : blow (C (X:L[X]))=C X := by simp [blow]
  rw [z];ring

theorem wh (J:L[X]) :
    h.eval (X*J)=X^3*s.V.eval J ∧ s.Kb.eval (X*J)=X^4*s.W.eval J := by
  have v:=congrArg (fun q:BiPoly L=>q.eval J) s.hb
  have w:=congrArg (fun q:BiPoly L=>q.eval J) s.Wb
  simp only [blow,coe_compRingHom,eval_comp,eval_mul,eval_C,eval_X,eval_pow] at v w
  exact ⟨v,w⟩

theorem slope {B:ℕ} (J:L[X]) (sol:Sol B f h (X*J)) :
    s.V.eval J≠0 ∧ s.W.eval J=s.V.eval J*J.derivative ∧
    ord (h.eval (X*J))=3+ord (s.V.eval J) := by
  obtain ⟨v,w⟩:=s.wh J
  have n:=sol.hn
  rw [v] at n
  have nv:=right_ne_zero_of_mul n
  refine ⟨nv,?_,?_⟩
  · have c:=sol.contact
    have d:=s.hA
    have u:=congrArg (fun p:BiPoly L=>p.eval (X*J)) d
    simp only [eval_mul,eval_C] at u
    rw [derivative_mul,derivative_X,one_mul,v] at c
    rw [Kb,eval_add,eval_mul,eval_X] at w
    apply mul_left_cancel₀ (pow_ne_zero 4 (X_ne_zero (R:=L)))
    linear_combination -w+c-J*u+J*v+X^3*J*s.V.eval J*CharTwo.two_eq_zero (R:=L[X])
  · rw [v,ord_mul (pow_ne_zero _ X_ne_zero) nv,ord_pow X_ne_zero,ord_X,mul_one]

theorem hsol {B:ℕ} {P:L[X]} (sol:Sol B f h P) :
    s.A.eval P≠0 ∧ h.eval P=X*s.A.eval P ∧ ord (h.eval P)=1+ord (s.A.eval P) := by
  have e:=congrArg (fun p:BiPoly L=>p.eval P) s.hA
  simp only [eval_mul,eval_C] at e
  have n:=sol.hn
  rw [e] at n
  have a:=right_ne_zero_of_mul n
  exact ⟨a,e,by rw [e,ord_mul X_ne_zero a,ord_X]⟩

theorem ksol {B:ℕ} {P:L[X]} (sol:Sol B f h P) :
    s.Kb.eval P=s.A.eval P*(P+X*P.derivative) := by
  rw [Kb,eval_add,eval_mul,eval_X,sol.contact,(s.hsol sol).2.1]
  ring

end Site

end Exception47

end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthExpBlow47

-- Source unit FourthExpClip47.lean
section UnitOfFourthExpClip47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6300
local notation (priority := high) "X" => Polynomial.X

variable {L:Type*} [Field L] [CharP L 2]

noncomputable section
namespace Exception47

theorem blown_eval {m:ℕ} {a b:BiPoly L} (e:blow a=C (X:L[X])^m*b) (J:L[X]) :
    a.eval (X*J)=X^m*b.eval J := by
  have v:=congrArg (fun q:BiPoly L=>q.eval J) e
  simp only [blow,coe_compRingHom,eval_comp,eval_mul,eval_C,eval_X,eval_pow] at v
  exact v

theorem clip_order {a b V W:BiPoly L} {m:ℕ} {α:L}
    (va:blow a=C (X:L[X])^m*(V*(X-C (C α))))
    (wb:blow b=C (X:L[X])^m*W) (unit:(residue W).eval α≠0)
    (J:L[X]) (vn:V.eval J≠0) (jn:J≠C α) (dv:V.eval J∣W.eval J) :
    a.eval (X*J)≠0 ∧ commonEvalOrder a b (X*J)=m+ord (V.eval J) := by
  have av:=blown_eval va J
  have bw:=blown_eval wb J
  rw [eval_mul,eval_sub,eval_X,eval_C] at av
  have an:a.eval (X*J)≠0 := by
    rw [av]
    exact mul_ne_zero (pow_ne_zero _ X_ne_zero) (mul_ne_zero vn (sub_ne_zero.mpr jn))
  refine ⟨an,le_antisymm ?_ ?_⟩
  · have eq:=(commonEvalOrder_powers a b (X*J) an (commonEvalOrder a b (X*J))).mp le_rfl
    by_cases e:J.eval 0=α
    · have h:(W.eval J).eval 0≠0 := by rw [eval_residue,e];exact unit
      have n:W.eval J≠0 := by intro z;rw [z,eval_zero] at h;contradiction
      have d:=(ord_iff (show b.eval (X*J)≠0 by rw [bw];exact mul_ne_zero (pow_ne_zero _ X_ne_zero) n) _).mpr eq.2
      rw [bw,ord_mul (pow_ne_zero _ X_ne_zero) n,ord_pow X_ne_zero,ord_X,ord_unit h] at d
      omega
    have d:=(ord_iff an _).mpr eq.1
    rw [av,ord_mul (pow_ne_zero _ X_ne_zero) (mul_ne_zero vn (sub_ne_zero.mpr jn)),
      ord_mul vn (sub_ne_zero.mpr jn),ord_pow X_ne_zero,ord_X,ord_unit
       (show (J-C α).eval 0≠0 by rw [eval_sub,eval_C];exact sub_ne_zero.mpr e)] at d
    omega
  · have d:=(ord_iff vn (ord (V.eval J))).mp le_rfl
    rw [commonEvalOrder_powers _ _ _ an,pow_add,av,bw]
    exact ⟨mul_dvd_mul dvd_rfl (dvd_mul_of_dvd_left d _),mul_dvd_mul dvd_rfl (d.trans dv)⟩

namespace Site
variable {f h:BiPoly L} (s:Site f h)

theorem clip {m:ℕ} {α:L} {p q H:BiPoly L} (mp:0< m) (small:m≤4)
    (dv:blow p=C (X:L[X])^m*(s.V*(X-C (C α))))
    (dw:blow q=C (X:L[X])^m*H)
    (nc: s.W.eval (C α)≠0) (un:(residue H).eval α≠0)
    (eq:∀ J:L[X],s.W.eval J=s.V.eval J*J.derivative→ s.V.eval J∣H.eval J)
    (B:ℕ) :
    ∃ t:Trunk (B+4) p q m m,∀P:L[X], Sol B f h P→ P.eval 0=0→
      t.tree.reward P+3=m+ord (h.eval P) := by
  have vn:s.V≠0 := by
    intro z
    have n:=congrArg (fun v:BiPoly L=>v.coeff 4) z
    simp only [V,coeff_add,coeff_C_mul_X_pow,coeff_C,coeff_zero] at n
    norm_num at n
    exact s.an n
  have hn:residue H≠0 := fun h=>un (by rw [h,eval_zero])
  have nz:H≠0 := fun h=>hn (by simp [h,residue])
  obtain ⟨t⟩:= trunk (B+4) mp le_rfl dv dw (mul_ne_zero vn (X_sub_C_ne_zero _)) nz
    (Or.inr ⟨hn,reduced_degree_le _ _ _ dw⟩)
  refine ⟨t,?_⟩
  intro P sol fit
  obtain ⟨J,rfl⟩:=(X_dvd_iff (f:=P)).mpr (by rw [coeff_zero_eq_eval_zero];exact fit)
  obtain ⟨n,k,r⟩:=s.slope J sol
  have jn:J≠C α := by
    intro z;subst J;apply nc;rw [k,derivative_C,mul_zero]
  obtain ⟨an,ordc⟩:= clip_order dv dw un J n jn (eq _ k)
  have := sol.cap
  have pay:=t.pay _ fit an (by omega)
  change t.tree.reward _=_ at pay
  omega

end Site

end Exception47

end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthExpClip47

-- Source unit FourthExpCover47.lean
section UnitOfFourthExpCover47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6300
local notation (priority := high) "X" => Polynomial.X

variable {L:Type*} [Field L] [CharP L 2]

noncomputable section
namespace Exception47

theorem boost_ok₀ : 9000≤9425 := by norm_num
theorem boost_ok₁ : 9000≤42256 := by norm_num
theorem boost_ok₂ : 9000≤32831 := by norm_num

def Goal (B:ℕ) (f h:BiPoly L) : Prop :=
  ∃d:Deck L,d.cost+2*9425^2≤9425^2*ord (resultant f h 5 4)+42256^2+6*42256*9425 ∧
  ∀P:L[X],Sol B f h P→9425*ord (h.eval P)+(if P.eval 0=0 then 42256 else 0)≤ d.reward P ∧
    d.count P ≤ ord (h.eval P)+2

def Off (B:ℕ) (f h:BiPoly L) (d:Deck L) : Prop :=
  (∀k∈d.keys,∀r,k≠0::r) ∧
  ∀P:L[X],Sol B f h P→ P.eval 0≠0→9425*ord (h.eval P)≤ d.reward P ∧ d.count P≤ ord (h.eval P)+2

theorem Off.zero {B:ℕ} {f h:BiPoly L} {e:Deck L} (o:Off B f h e)
    (P:L[X]) (hit:P.eval 0=0) : e.count P=0 := by
  apply Finset.sum_eq_zero
  intro k hk
  apply if_neg
  intro h
  cases k with
  | nil => exact e.pos _ hk rfl
  | cons x r =>
    have u:=(matches_cons _ _ _).mp h
    exact o.1 _ hk r (congrArg (fun y=>y::r) (u.1.trans hit))

theorem bare (U:Finset L) (nz:0∉U) :
    ∃d:Deck L,d.cost=9425^2*U.card ∧
      (∀k∈d.keys,∀r,k≠0::r) ∧
      (∀P:L[X],P.eval 0∈U→ d.reward P=9425 ∧ d.count P=1) := by
  let j:L→ List L:=fun z=>[z]
  have inj:Function.Injective j := by intro x y e;exact (List.cons.inj e).1
  let d:Deck L:=⟨U.image j,fun _=>9425,by
    intro k hk
    obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp hk
    exact List.cons_ne_nil _ _,fun _ _=>boost_ok₀⟩
  have sm (P:L[X]) (h:P.eval 0∈U) (w:ℕ) :
      (∑k∈d.keys,if keyMatches k P then w else 0)=w := by
    change (∑k∈U.image j,if keyMatches k P then w else 0)=w
    rw [Finset.sum_image inj.injOn,Finset.sum_eq_single_of_mem (P.eval 0) h]
    · apply if_pos
      exact (matches_cons _ _ _).mpr ⟨rfl,fun i=>Fin.elim0 i⟩
    intro z _ ne
    exact if_neg (fun m=>ne ((matches_cons _ _ _).mp m).1)
  refine ⟨d,?_,?_,fun P h=>⟨sm P h 9425,sm P h 1⟩⟩
  · change (∑_∈U.image j,(9425:ℕ)^2)=_
    rw [Finset.sum_const,Finset.card_image_of_injective U inj,smul_eq_mul,mul_comm]
  intro k hk r e
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hk
  exact nz ((List.cons.inj e).1 ▸ hx)

namespace Trunk
variable {B m n:ℕ} {p q:BiPoly L} (t:Trunk B p q m n)
theorem boost {f h:BiPoly L} {N:ℕ} {e:Deck L} (o:Off N f h e) (w:ℕ) (hw:9000≤ w)
    (fit:∀P:L[X],Sol N f h P→ P.eval 0=0→
      9425*ord (h.eval P)+42256≤9425*t.tree.reward P+w ∧ t.tree.reward P≤ ord (h.eval P)+1)
    (cost:9425^2*t.tree.squareMass+w^2+2*(9425*m*w)+e.cost+2*9425^2≤
      9425^2*ord (resultant f h 5 4)+42256^2+6*42256*9425) : Goal N f h := by
  obtain ⟨d,c,r,key,_,top,val⟩:=t.raw
  let b:Deck L:=⟨{[0]},fun _=>w,by simp,fun _ _=>hw⟩
  have sm (P:L[X]) (v:ℕ) :
      (∑k∈b.keys,if keyMatches k P then v else 0)=(if P.eval 0=0 then v else 0) := by
    have empty:keyMatches [] (sectionTail P) := fun i=>Fin.elim0 i
    simp only [b,Finset.sum_singleton,matches_cons,empty,and_true,eq_comm]
  have bc:b.cost=w^2 := by simp [Deck.cost,b]
  have mix:(∑k∈e.keys,if k∈(d.overlay b).keys then (d.overlay b).wt k*e.wt k else 0)=0 := by
    apply Finset.sum_eq_zero
    intro k hk
    apply if_neg
    intro h
    rcases Finset.mem_union.mp h with u|u
    · obtain ⟨a,ha⟩:=key _ u
      exact o.1 _ hk _ ha
    exact o.1 _ hk _ (Finset.mem_singleton.mp u)
  refine ⟨(d.overlay b).overlay e,?_,?_⟩
  · rw [Deck.overlay_cost,mix,Deck.overlay_cost,bc,c,mul_zero,add_zero]
    simpa only [b,Finset.sum_singleton,if_pos top,val] using cost
  intro P sol
  have le:=(Deck.overlay_count (d.overlay b) e P).trans
    (Nat.add_le_add_right ((Deck.overlay_count d b P).trans (Nat.add_le_add_right (r P).2 _)) _)
  have br:b.reward P=if P.eval 0=0 then w else 0 := sm P w
  have bc:b.count P=if P.eval 0=0 then 1 else 0 := sm P 1
  rw [bc] at le
  rw [Deck.overlay_reward,Deck.overlay_reward,(r P).1,br]
  by_cases hit:P.eval 0=0
  · obtain ⟨l,u⟩:=fit P sol hit
    rw [if_pos hit] at le
    rw [if_pos hit,if_pos hit]
    rw [o.zero P hit] at le
    omega
  obtain ⟨l,u⟩:=o.2 P sol hit
  rw [if_neg hit,t.absent P hit] at le
  rw [if_neg hit,if_neg hit]
  omega

theorem cover {f h:BiPoly L} {N:ℕ} {e:Deck L} (o:Off N f h e) (mm:m=3∨m=4)
    (fit:∀P:L[X],Sol N f h P→ P.eval 0=0→ t.tree.reward P+3=m+ord (h.eval P))
    (cost:9425^2*(t.tree.squareMass+2)+e.cost≤
      9425^2*(ord (resultant f h 5 4)+(if m=3 then 0 else 7))) : Goal N f h := by
  rcases mm with rfl|rfl
  · refine t.boost o 42256 boost_ok₁ (fun P sol hit=>?_) ?_
    · have :=fit _ sol hit;omega
    rw [if_pos rfl] at cost
    omega
  refine t.boost o 32831 boost_ok₂ (fun P sol hit=>?_) ?_
  · have :=fit _ sol hit;omega
  rw [if_neg (show (4:ℕ)≠3 by decide)] at cost
  omega
end Trunk

end Exception47

end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthExpCover47

-- Source unit FourthExpMiss47.lean
section UnitOfFourthExpMiss47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix
open Polynomial B6401ContactKerD B6401KerDOrders
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6300
local notation (priority := high) "X" => Polynomial.X

variable {L:Type*} [Field L] [CharP L 2]

noncomputable section
namespace Exception47

namespace Site
variable {f h:BiPoly L} (s:Site f h)

theorem ar : residue s.A=C (s.a.eval 0)*X^4+C (s.b.eval 0)*X^2 := by simp [A,residue]
theorem kr : residue s.Kb=C (s.d.eval 0)*X^4 := by rw [s.explicit];simp [residue]

theorem miss {B:ℕ} {P:L[X]} (sol:Sol B f h P) (nz:P.eval 0≠0) :
    (s.A.eval P).eval 0=s.d.eval 0*P.eval 0^3 ∧
    s.a.eval 0*P.eval 0^2+s.d.eval 0*P.eval 0+s.b.eval 0=0 := by
  have e:=congrArg (fun p:L[X]=>p.eval 0) (s.ksol sol)
  rw [eval_residue,s.kr,eval_mul,eval_C,eval_pow,eval_X,eval_mul,eval_add,eval_mul,eval_X,
    zero_mul,add_zero] at e
  have u:(s.A.eval P).eval 0=s.d.eval 0*P.eval 0^3 := by
    apply mul_right_cancel₀ nz
    rw [←e]
    ring
  refine ⟨u,?_⟩
  rw [eval_residue,s.ar,eval_add,eval_mul,eval_mul,eval_C,eval_C,eval_pow,eval_pow,eval_X] at u
  apply mul_right_cancel₀ (pow_ne_zero 2 nz)
  linear_combination u+s.d.eval 0*P.eval 0^3*CharTwo.two_eq_zero (R:=L)

theorem prim (d:s.d.eval 0=0) : residue s.A≠0 := by
  intro z
  have e:=s.kr
  rw [d,map_zero,zero_mul] at e
  rw [Kb,residue,Polynomial.map_add,Polynomial.map_mul] at e
  change residue f+_ * residue s.A=0 at e
  rw [z,mul_zero,add_zero] at e
  exact s.fr e

theorem bad {B:ℕ} {P:L[X]} (d:s.d.eval 0=0) (sol:Sol B f h P) (nz:P.eval 0≠0) :
    s.a.eval 0≠0 ∧ s.b.eval 0≠0 ∧ 2≤ ord (h.eval P) := by
  obtain ⟨u,e⟩:=s.miss sol nz
  rw [d,zero_mul,add_zero] at e
  rw [d,zero_mul] at u
  have an:s.a.eval 0≠0 := by
    intro z
    rw [z,zero_mul,zero_add] at e
    apply s.prim d
    rw [s.ar,z,e,map_zero,zero_mul,zero_mul,add_zero]
  have bn:s.b.eval 0≠0 := by
    intro z;rw [z,add_zero] at e;exact mul_ne_zero an (pow_ne_zero _ nz) e
  obtain ⟨n,_,v⟩:=s.hsol sol
  exact ⟨an,bn,by rw [v];exact Nat.add_le_add_left ((ord_iff n 1).mpr
    (by rw [pow_one,X_dvd_iff,coeff_zero_eq_eval_zero];exact u)) 1⟩

theorem simple (B:ℕ) (d:s.d.eval 0≠0) :
    ∃e:Deck L,Off B f h e ∧ e.cost≤9425^2*(if s.a.eval 0=0 then 1 else 2) := by
  let g:=C (s.a.eval 0)*X^2+C (s.d.eval 0)*X+C (s.b.eval 0)
  have gn:g≠0 := by
    intro z
    have e:=congrArg (fun p:L[X]=>p.coeff 1) z
    apply d
    simpa [g,coeff_add,coeff_C_mul_X_pow,coeff_C_mul,coeff_X,coeff_C] using e
  have dg:g.natDegree≤(if s.a.eval 0=0 then 1 else 2) := by
    split_ifs with h
    · simp only [g,h,map_zero,zero_mul,zero_add]
      exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by simp)) (by simp))
    exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
      (max_le (natDegree_mul_le.trans (by simp)) (natDegree_mul_le.trans (by simp)))) (by simp))
  let U:=g.roots.toFinset.erase 0
  obtain ⟨e,c,k,p⟩:= bare U (Finset.notMem_erase _ _)
  have card : U.card≤(if s.a.eval 0=0 then 1 else 2) :=
    (Finset.card_erase_le).trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans dg))
  refine ⟨e,⟨k,?_⟩,by rw [c];exact Nat.mul_le_mul_left _ card⟩
  intro P sol nz
  obtain ⟨u,v⟩:=s.miss sol nz
  have e0:(s.A.eval P).eval 0≠0 := by rw [u];exact mul_ne_zero d (pow_ne_zero _ nz)
  have hu:P.eval 0∈U := by
    refine Finset.mem_erase.mpr ⟨nz,Multiset.mem_toFinset.mpr ((mem_roots gn).mpr ?_)⟩
    change g.eval (P.eval 0)=0
    simpa [g] using v
  obtain ⟨r,j⟩:=p P hu
  rw [(s.hsol sol).2.2,ord_unit e0,r,j]
  norm_num

end Site

end Exception47

end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix
end UnitOfFourthExpMiss47
