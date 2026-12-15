import ProximityPrize.SubmissionBinaryLower.Binary6407Table4Common
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthCloseCost47
import ProximityPrize.SubmissionBinaryLower.GroupOfSquarePayment6430
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTNormalize47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthChartGuard47
import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432
import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearDecompose6407
import ProximityPrize.SubmissionBinaryLower.GroupOfPrefixFiniteChart6407
import ProximityPrize.SubmissionBinaryLower.GroupOfRegularSystem
import ProximityPrize.SubmissionBinaryLower.GroupOfExactP0Weight6407
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthBundle47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthMoveRes47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthPencilData47
import ProximityPrize.SubmissionBinaryLower.GInput47
set_option Elab.async false

section
namespace ProximityPrize.SubmissionBinaryLower.Tangent47
open B6407Table4Common
set_option autoImplicit false

section
def Fits47 (D:KerD45Data) : Prop :=
  (D.n0≤680 ∧ 100000*(D.W_F-5242874)+211665*D.n0+130422*D.n1+295459*D.a0≤29987053000+119748*D.n3) ∨
  (680≤ D.n0 ∧ 100000*(D.W_F-5242874)+227771*D.n0+130566*D.n1+241563*D.a0≤29989006000+119716*D.n3)
end
end ProximityPrize.SubmissionBinaryLower.Tangent47
end

section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}


attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
section
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
namespace LinearJet.Pencil.Reduced
open Anchor47
variable {B:K→ K[X]}

def SideG (x:Pin f w g P Az) (p:j.Pencil) (B:K→ K[X]) :=
  (∀z h, ∃s : KerD45Syzygy (x.d z h).D, GTame47 s) ∧
  ∀y:K,p.Good y→∃m:K[X],p.Spec47 y m ∧ B y=p.wj47 y m

def SideA (x:Pin f w g P Az) :=
  ∀z h, ∃s : KerD45Syzygy (x.d z h).D, AbInput47 s

def AbSide47 (x:Pin f w g P Az) (p:j.Pencil) (B:K→ K[X]) :=
  SideA x ∧ ∀y:K,∀h:p.Good y,∃s:KerD45Syzygy (x.d y h.mem).D,
    AbInput47 s ∧ B y=delta s

theorem reserve (x:Pin f w g P Az) (p:j.Pencil) (rate:ℕ)
    (side : ((∀z h, ∃s : KerD45Syzygy (x.d z h).D, GTame47 s) ∧ rate=1700000000000000000) ∨
      (SideA x ∧ rate=280000000000000000)) :
    ∃ B:K→ K[X],(∀y:K,p.Good y→ B y≠0∧(B y).natDegree≤40000000) ∧ ((SideG x p B ∧ rate=1700000000000000000) ∨ (AbSide47 x p B ∧ rate=280000000000000000)) := by
  rcases side with ⟨m,rateG⟩|a
  · have pick (y:K) (h:p.Good y) : ∃n:K[X],p.Spec47 y n := by
      obtain ⟨s,t⟩:=m y h.mem
      have g:Equiv.Agree w y s :=
        ⟨x.a y h.mem,x.b y h.mem,x.c y h.mem,x.m1 y h.mem,x.m2 y h.mem⟩
      obtain ⟨l,c,_⟩:=LinearJet.Pencil.move_reserve47 g t.1 h
      exact ⟨l,c⟩
    choose! n e using pick
    exact ⟨fun y=>p.wj47 y (n y),fun y h=>⟨(e y h).wn,(e y h).cap⟩,
      Or.inl ⟨⟨m,fun y h=>⟨n y,e y h,rfl⟩⟩,rateG⟩⟩
  · have pick (y:K) (h:p.Good y) :
        ∃b:K[X],∃s:KerD45Syzygy (x.d y h.mem).D, AbInput47 s ∧ b=delta s := by
      obtain ⟨s,t⟩:=a.1 y h.mem
      exact ⟨_,s,t,rfl⟩
    choose! b hb using pick
    refine ⟨b,?_,Or.inr ⟨⟨a.1,hb⟩,a.2⟩⟩
    intro y h
    obtain ⟨s,⟨t,_,bad,_⟩,e⟩:=hb y h
    rw [e]
    have nr:¬FourthRow47 (x.d y h.mem).D := by
      intro q
      apply bad
      unfold CrossObjective6430
      right;right;right;right;right;right;right;right
      exact q
    have := (t.guard47 nr).2.2.2.2.2.1
    have d:=syz_degree s
    rw [show wY=1048575 from rfl] at d
    exact ⟨delta_nonzero _,by omega⟩
namespace Equiv
variable (u:v.Equiv w)

structure Admit (B:K→ K[X]) (g:Model u₀ u₁ q) (y:K) : Prop where
  mem:y∈u.V
  good:p.Good y
  rx:IsCoprime (p.r u.z) (p.xh y)
  rg:IsCoprime (p.r u.z) (graph w y)
  rb:IsCoprime (p.r u.z) (B y)
  sn:IsCoprime (p.r y) Ndom
  sr:IsCoprime (p.r y) (p.r u.z)
  st:IsCoprime (p.r y) v.t
  sa:IsCoprime (p.r y) (f.a u.z)
  safe:Roof47.safe v g y

theorem admit (hq:q=1∨q=2) (wide:f.Wider) (ch:Chosen u g B) :
    ∃U⊆u.V,u.V.card≤ U.card+58000000 ∧ ∀y∈U,u.Admit B g y := by
  obtain ⟨L,sl,k,ok⟩:=ch.cover
  have n:Ndom≠0:=by intro e;simpa [e] using locator_degree
  have a:=f.an _ u.hz.mem
  have t:=mul_ne_zero v.tn a
  have r:=mul_ne_zero u.hz.rn t
  obtain ⟨U,sub,sz,good⟩:=p.clean hq L _ (mul_ne_zero n r)
  rw [natDegree_mul n r,locator_degree,natDegree_mul u.hz.rn t,natDegree_mul v.tn a] at sz
  have := v.td wide u.hz
  have := f.ad _ u.hz.mem
  have := u.hz.rg
  refine ⟨U,sub.trans sl,by omega,?_⟩
  intro y h
  have b:=good y h
  have r:=b.of_mul_right_right
  have t:=r.of_mul_right_right
  obtain ⟨e,sf⟩:=ok y (sub h)
  have f:=e.of_mul_right_left
  exact ⟨sl (sub h),u.good y (sl (sub h)),f.of_mul_right_left,f.of_mul_right_right,
    e.of_mul_right_right,b.of_mul_right_left,r.of_mul_right_left,t.of_mul_right_left,
    t.of_mul_right_right,sf⟩

end Equiv

end LinearJet.Pencil.Reduced

end
end Family47
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end

section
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


section
noncomputable def Tloss47 (D:KerD45Data) (t:K[X]) :=
  (Finset.univ.filter fun i=> D.k i=1 ∧ t.eval (BinaryIRSProfile.domain i)=0).card

theorem Tloss47_n (D:KerD45Data) (t:K[X]) : Tloss47 D t≤ D.n1 := by
  unfold Tloss47 KerD45Data.n1
  apply Finset.card_le_card
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩

theorem Tloss47_t (D:KerD45Data) {t:K[X]} (tn:t≠0) : Tloss47 D t≤ t.natDegree := by
  let V:=Finset.univ.filter fun i=> D.k i=1 ∧ t.eval (BinaryIRSProfile.domain i)=0
  have st:V.image BinaryIRSProfile.domain⊆t.roots.toFinset:=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp ha
    exact Multiset.mem_toFinset.mpr ((mem_roots tn).mpr (Finset.mem_filter.mp hi).2.2)
  have b:=Finset.card_le_card st
  rw [Finset.card_image_of_injective _ BinaryIRSProfile.domain.injective] at b
  exact b.trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end

section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}


attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
section
namespace Family47
variable {S : Finset K} {q : ℕ} {u₀ u₁:I→ K} {g:Model u₀ u₁ q} {P:K→ K[X]} {Az:K→ Finset I}
variable {f:Family47 S q} {w:f.Rich} {j:f.LinearJet} {p:j.Pencil} {v:p.Reduced}

noncomputable section
namespace LinearJet.Pencil.Reduced.Equiv
variable (u:v.Equiv w)
variable {B:K→ K[X]} {U:Finset K}
open Roof47

private theorem noroot {D:K[X]} (h:IsCoprime D Ndom) (i:I) :
    D.eval (BinaryIRSProfile.domain i)≠0 := by
  intro e
  obtain ⟨a,b,c⟩:=h
  have t:=congrArg (fun p:K[X]=>p.eval (BinaryIRSProfile.domain i)) c
  simp only [eval_add,eval_mul,e,locator_root,mul_zero,add_zero,eval_one,zero_ne_one] at t

def aligned (u:v.Equiv w) (g:Model u₀ u₁ q) (y:K) (i:I) : Prop :=
  (u.denom y).eval (BinaryIRSProfile.domain i)*(u₀ i+u.z^q*u₁ i)+
    (v.u u.z y).eval (BinaryIRSProfile.domain i)=
    (u₀ i+y^q*u₁ i)*(u.denom u.z).eval (BinaryIRSProfile.domain i)

def lost (x:Pin f w g P Az) (y:K) : Finset I :=
  (Az y).filter (fun i=>v.t.eval (BinaryIRSProfile.domain i)=0 ∨ ¬u.aligned g y i)

theorem lost_le (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
    (all:∀y∈U,u.Admit B g y) (sz:6≤ U.card)
    (y:K) : (u.lost x y).card≤(x.d u.z u.hz.mem).D.n0+v.t.natDegree := by
  let H:=Finset.univ.filter fun i:I=>g.k i=0
  let T:=Finset.univ.filter fun i:I=>v.t.eval (BinaryIRSProfile.domain i)=0
  have td:T.card≤ v.t.natDegree := by
    have st:T.image BinaryIRSProfile.domain⊆v.t.roots.toFinset := by
      intro a ha
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp ha
      exact Multiset.mem_toFinset.mpr ((mem_roots v.tn).mpr (Finset.mem_filter.mp hi).2)
    have b:=Finset.card_le_card st
    rw [Finset.card_image_of_injective _ BinaryIRSProfile.domain.injective] at b
    exact b.trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
  have sub:u.lost x y ⊆ H∪T := by
    intro i hi
    have sub:U⊆u.V:=fun z h=>(all z h).mem
    by_cases zero:g.k i=0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,zero⟩)
    by_cases t:v.t.eval (BinaryIRSProfile.domain i)=0
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,t⟩)
    have yn (z:K) (h:z∈U) : (u.denom z).eval (BinaryIRSProfile.domain i)≠0 := by
      rw [denom,eval_mul];exact mul_ne_zero (noroot (all z h).sn i) t
    have zn : (u.denom u.z).eval (BinaryIRSProfile.domain i)≠0 := by
      rw [denom,eval_mul];exact mul_ne_zero (noroot ch.rn i) t
    exact False.elim (((Finset.mem_filter.mp hi).2.resolve_left t)
      (u.rigid x hq sub sz i (Nat.one_le_iff_ne_zero.mpr zero) yn zn y))
  have h:(x.d u.z u.hz.mem).D.n0=H.card:=by unfold n0;rw [(x.d u.z u.hz.mem).orders]
  rw [h]
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add (le_refl H.card) td))
open Sphere47
theorem lost_sharp (x:Pin f w g P Az) (hq:q=1∨q=2) (ch:Chosen u g B)
    (all:∀y∈U,u.Admit B g y) (sz:6≤ U.card)
    (y:K) (hy:y∈U) : (u.lost x y).card≤(x.d y (all y hy).good.mem).D.a0+Tloss47 (x.d u.z u.hz.mem).D v.t := by
  let H:=(Az y).filter fun i:I=>g.k i=0
  let T:=Finset.univ.filter fun i:I=>g.k i=1 ∧ v.t.eval (BinaryIRSProfile.domain i)=0
  have sub:u.lost x y ⊆ H∪T := by
    intro i hi
    have sub:U⊆u.V:=fun z h=>(all z h).mem
    by_cases zero:g.k i=0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,zero⟩)
    by_cases t:v.t.eval (BinaryIRSProfile.domain i)=0
    · have low:¬2≤ g.k i:=fun hi=>u.tclear47 x hq i hi ch.rt t
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,t⟩)
    have yn (z:K) (h:z∈U) : (u.denom z).eval (BinaryIRSProfile.domain i)≠0 := by
      rw [denom,eval_mul];exact mul_ne_zero (noroot (all z h).sn i) t
    have zn : (u.denom u.z).eval (BinaryIRSProfile.domain i)≠0 := by
      rw [denom,eval_mul];exact mul_ne_zero (noroot ch.rn i) t
    exact False.elim (((Finset.mem_filter.mp hi).2.resolve_left t)
      (u.rigid x hq sub sz i (Nat.one_le_iff_ne_zero.mpr zero) yn zn y))
  unfold a0 Tloss47
  rw [(x.d u.z u.hz.mem).orders,(x.d y (all y hy).good.mem).orders,(x.d y (all y hy).good.mem).fitSet]
  exact (Finset.card_le_card sub).trans (Finset.card_union_le _ _)

theorem many (x:Pin f w g P Az) (y:K) (hy:y∈u.V) :
    1479141≤(fitsProjective47 (x.d u.z u.hz.mem).D (u.numer y) (u.denom y) v.t).card+
      (u.lost x y).card := by
  let d:=x.d y (u.good y hy).mem
  have n:1479141≤ d.D.Az.card:=d.D.hAz_card
  have s:d.D.Az⊆fitsProjective47 (x.d u.z u.hz.mem).D (u.numer y) (u.denom y) v.t∪u.lost x y := by
    intro i hi
    by_cases h:v.t.eval (BinaryIRSProfile.domain i)=0 ∨ ¬u.aligned g y i
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨d.fitSet ▸ hi,h⟩)
    push Not at h
    refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1,?_⟩)
    have a:=h.2
    unfold aligned at a
    rw [numer,x.msg y (u.good y hy).mem,eval_add,eval_mul,d.D.hagree i hi,
      d.received,(x.d u.z u.hz.mem).received]
    change (u.denom u.z).eval _*(_+_)+_=_
    linear_combination a + (u.denom u.z).eval (BinaryIRSProfile.domain i)*
      (u₀ i+y^q*u₁ i)*CharTwo.two_eq_zero (R:=K) -
      (u.denom y).eval (BinaryIRSProfile.domain i)*(u₀ i+u.z^q*u₁ i)*CharTwo.two_eq_zero (R:=K)
  exact n.trans ((Finset.card_le_card s).trans (Finset.card_union_le _ _))
end LinearJet.Pencil.Reduced.Equiv

end
end Family47
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end

section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.Tangent47
open Polynomial B6401ContactKerD B6407Prefix
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5800
local notation (priority := high) "X" => Polynomial.X
variable {K:Type*} [Field K] [CharP K 2]

section
def Wt (G:BiPoly K) (n:ℕ) := ∀a b:ℕ,a+2*b< n→(G.coeff b).coeff a=0
variable {R S:BiPoly K} {n m:ℕ}

theorem Wt.add (r:Wt R n) (s:Wt S n) : Wt (R+S) n := by
  intro i j h
  rw [coeff_add,coeff_add,r i j h,s i j h,add_zero]

theorem Wt.mul (r:Wt R n) (s:Wt S m) : Wt (R*S) (n+m) := by
  intro i j h
  rw [coeff_mul,finset_sum_coeff]
  refine Finset.sum_eq_zero fun u hu=>?_
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun v hv=>?_
  by_cases a:v.1+2*u.1< n
  · rw [r _ _ a,zero_mul]
  have x:=_root_.Finset.HasAntidiagonal.mem_antidiagonal.mp hu
  have y:=_root_.Finset.HasAntidiagonal.mem_antidiagonal.mp hv
  rw [s _ _ (by omega),mul_zero]

theorem Wt.mono (h:Wt R n) (le:m≤ n):Wt R m:=fun i j l=>h i j (l.trans_le le)

theorem Wt.dx (r:Wt R n) : Wt (dXBi R) (n-1) := by
  intro i j h
  rw [coeff_dXBi,coeff_derivative,r _ _ (by omega),zero_mul]

theorem Wt.dy (r:Wt R n) : Wt R.derivative (n-2) := by
  intro i j h
  rw [coeff_derivative,←map_natCast (C:K→+*K[X]),←map_one (C:K→+*K[X]),←map_add,coeff_mul_C,r i _ (by omega),zero_mul]

theorem Wt.div {H F:BiPoly K} (h:Wt R n) (eq:H*dXBi R=F*R.derivative)
    (u:(H.coeff 0).coeff 0≠0) (f:Wt F 2) : Wt (dXBi R) n := by
  let c:=(H.coeff 0).coeff 0
  have hn:Wt (H+C (C c)) 1 := by
    intro i j l
    obtain rfl:i=0:=by omega
    obtain rfl:j=0:=by omega
    simp [c,CharTwo.add_self_eq_zero]
  have r:=((hn.mul h.dx).mono (by omega:n≤1+(n-1))).add
    ((f.mul h.dy).mono (by omega))
  rw [←eq,add_mul,add_comm (_*_+_),←add_assoc,CharTwo.add_self_eq_zero,zero_add] at r
  intro i j l
  have e:=r i j l
  rw [coeff_C_mul,coeff_C_mul] at e
  exact (mul_eq_zero.mp e).resolve_left u

theorem reach (H F G:BiPoly K) (d:ℕ)
    (eq:H*dXBi G=F*G.derivative) (u:(H.coeff 0).coeff 0≠0) (f:Wt F 2)
    (tests:∀a b:ℕ,a+b< d→(G.coeff b).coeff (2*a)=0) : Wt G (2*d) := by
  suffices ∀n:ℕ,n≤2*d→ Wt G n from this _ le_rfl
  intro n
  induction n with
  | zero => intro _ _ _ l;omega
  | succ n ih =>
    intro nd i j l
    by_cases h:i%2=0
    · rw [show i=2*(i/2) by omega]
      exact tests _ _ (by omega)
    have t:=((ih (by omega)).div eq u f) (i-1) j (by omega)
    have e:((↑(i-1):K))=0 := (CharP.cast_eq_zero_iff K 2 _).mpr (by omega)
    rw [coeff_dXBi,coeff_derivative,e,zero_add,mul_one,show i-1+1=i by omega] at t
    exact t
end
section
theorem dxC (a:K[X]) : dXBi (C a)=C a.derivative := by
  ext j i
  simp only [coeff_dXBi,coeff_C]
  split <;> simp

theorem dxX : dXBi (X:BiPoly K)=0 := by
  ext j i
  rw [coeff_dXBi,coeff_X]
  split <;> simp

theorem dcomp (G A:BiPoly K) :
    dXBi (G.comp A)=(dXBi G).comp A+G.derivative.comp A*dXBi A := by
  refine Polynomial.induction_on (motive:=fun F=>dXBi (F.comp A)=(dXBi F).comp A+F.derivative.comp A*dXBi A) G ?_ ?_ ?_
  · intro a
    rw [C_comp,dxC,C_comp,derivative_C,zero_comp,zero_mul,add_zero]
  · intro p q hp hq
    rw [add_comp,dXBi_add,hp,hq,dXBi_add,derivative_add,add_comp,add_comp]
    ring
  · intro n a h
    rw [pow_succ,←mul_assoc]
    generalize C a*X^n=p at h ⊢
    rw [mul_comp,X_comp,dXBi_mul,h,dXBi_mul,dxX,mul_zero,
        add_zero,mul_comp,X_comp,derivative_mul,derivative_X,mul_one,add_comp,mul_comp,X_comp]
    ring

noncomputable def shear (c:K) : BiPoly K:=X+C (C c*X)
theorem dxshear (c:K) : dXBi (shear c)=C (C c) := by
  rw [shear,dXBi_add,dxX,zero_add,dxC,derivative_mul,derivative_C,derivative_X,zero_mul,zero_add,mul_one]
theorem dyshear (c:K) : derivative (shear c)=1 := by simp [shear]

theorem constshear (c:K) (G:BiPoly K) :
    ((G.comp (shear c)).coeff 0).coeff 0=(G.coeff 0).coeff 0 := by
  rw [coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero,eval_comp,shear,eval_add,eval_X,eval_C,zero_add,
    coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero]
  have e (x:K[X]) : (G.eval x).eval 0 = (G.map (evalRingHom 0)).eval (x.eval 0) :=
    (Polynomial.eval_map_apply (f:=evalRingHom 0) (p:=G) x).symm
  rw [e,e,eval_mul,eval_X,mul_zero,eval_zero]

theorem dres (c:K) (f h:BiPoly K) (fx:dXBi f=0) (hy:h.derivative=0)
    (fy:f.derivative=dXBi h) :
    dXBi (f.comp (shear c)+C (C c)*h.comp (shear c))=0 := by
  rw [dXBi_add,dcomp,dXBi_mul,dxC,derivative_C,map_zero,zero_mul,zero_add,dcomp,dxshear,
    fx,hy,fy,zero_comp,zero_mul,zero_add,add_zero,mul_comm,CharTwo.add_self_eq_zero]

theorem pres (c:K) (f h G:BiPoly K) (graph:h*dXBi G=f*G.derivative) :
    h.comp (shear c)*dXBi (G.comp (shear c))=
    (f.comp (shear c)+C (C c)*h.comp (shear c))*(G.comp (shear c)).derivative := by
  rw [dcomp,dxshear,derivative_comp,dyshear]
  have e:=congrArg (fun z:BiPoly K=>z.comp (shear c)) graph
  rw [mul_comp,mul_comp] at e
  linear_combination e
theorem tangent_wt (c:K) (f h G:BiPoly K) (d:ℕ)
    (hn:(h.coeff 0).coeff 0≠0) (mc:c*(h.coeff 0).coeff 0=(f.coeff 0).coeff 0)
    (fx:dXBi f=0) (hy:h.derivative=0) (fy:f.derivative=dXBi h)
    (graph:h*dXBi G=f*G.derivative)
    (tests:∀a b:ℕ,a+b< d→((G.comp (shear c)).coeff b).coeff (2*a)=0) :
    Wt (G.comp (shear c)) (2*d) := by
  refine reach _ _ _ d (pres c f h G graph) (by rwa [constshear]) ?_ tests
  intro i j ij
  obtain rfl:j=0:=by omega
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · rw [coeff_add,coeff_C_mul,coeff_add,coeff_C_mul,constshear,constshear,mc,CharTwo.add_self_eq_zero]
  · have e:=congrArg (fun p:BiPoly K=>(p.coeff 0).coeff 0) (dres c f h fx hy fy)
    rw [coeff_dXBi,coeff_derivative] at e
    simpa using e
end
section
theorem scale (G:BiPoly K) (P:K[X]) (d:ℕ) (u:Wt G (2*d)) (v:X^2∣P) :
    X^(2*d)∣G.eval P := by
  rw [eval_eq_sum_range]
  apply Finset.dvd_sum
  intro j hj
  have a:X^(2*d-2*j)∣G.coeff j:=X_pow_dvd_iff.mpr (fun i h=>u i j (by omega))
  have b:=pow_dvd_pow_of_dvd v j
  rw [←pow_mul] at b
  exact (pow_dvd_pow _ (by omega:2*d≤2*d-2*j+2*j)).trans
    (by rw [pow_add];exact mul_dvd_mul a b)

theorem unshear (G:BiPoly K) (c:K) (d:ℕ) (h:Wt (G.comp (shear c)) (2*d)) : OrdinaryOrder G d := by
  have u:=blow_divisible (G.comp (shear c)) d (fun i j l=>h i j (by omega))
  have v: C (X:K[X])^d ∣ blow G := by
    obtain ⟨R,r⟩:=u
    let P:BiPoly K:=X-C (C c)
    have t:(blow (G.comp (shear c))).comp P=blow G := by
      change ((G.comp (shear c)).comp (C X*X)).comp P=G.comp (C X*X)
      rw [comp_assoc,comp_assoc,shear]
      simp only [add_comp,mul_comp,C_comp,X_comp]
      unfold P
      rw [map_mul]
      congr 1
      ring
    rw [←t,r,mul_comp,pow_comp,C_comp]
    exact dvd_mul_right _ _
  rw [←map_pow,C_dvd_iff_dvd_coeff] at v
  intro i j ij
  have b:=v j
  rw [blow_coeff] at b
  have e:=X_pow_dvd_iff.mp b (i+j) (by omega)
  rwa [coeff_X_pow_mul] at e

theorem local47 (f h G:BiPoly K) (d:ℕ)
    (hn:(h.coeff 0).coeff 0≠0) (fx:dXBi f=0) (hy:h.derivative=0)
    (fy:f.derivative=dXBi h) (graph:h*dXBi G=f*G.derivative)
    (tests:∀a b:ℕ,a+b< d→((G.comp (X+C (C ((f.coeff 0).coeff 0/(h.coeff 0).coeff 0)*X))).coeff b).coeff (2*a)=0) :
    OrdinaryOrder G d ∧ ∀P:K[X],P.eval 0=0→ f.eval P=h.eval P*P.derivative →
      X^(2*d)∣G.eval P := by
  let c:=(f.coeff 0).coeff 0/(h.coeff 0).coeff 0
  have wt:=tangent_wt c f h G d hn (div_mul_cancel₀ _ hn) fx hy fy graph tests
  refine ⟨unshear G c d wt,?_⟩
  intro P p e
  have b (R:BiPoly K) : (R.eval P).eval 0=(R.coeff 0).coeff 0 := by
    have r (x:K[X]) : (R.eval x).eval 0 = (R.map (evalRingHom 0)).eval (x.eval 0) :=
      (Polynomial.eval_map_apply (f:=evalRingHom 0) (p:=R) x).symm
    rw [r,p,←coeff_zero_eq_eval_zero,coeff_map,coe_evalRingHom,←coeff_zero_eq_eval_zero]
  have pc:P.coeff 1=c := by
    have r:=congrArg (fun t:K[X]=>t.eval 0) e
    rw [b,eval_mul,b,←coeff_zero_eq_eval_zero,coeff_derivative] at r
    simp only [Nat.cast_zero,zero_add,mul_one] at r
    unfold c
    exact (eq_div_iff hn).mpr (by rw [mul_comm];exact r.symm)
  have pd:X^2∣P-C c*X := by
    rw [X_pow_dvd_iff]
    intro i hi
    interval_cases i
    · simp [coeff_zero_eq_eval_zero,p]
    · simp [pc]
  have s:=scale _ _ d wt pd
  rw [eval_comp,shear,eval_add,eval_X,eval_C,sub_add_cancel] at s
  exact s
end
section
open B6401KerDOrders B6401QuotInterp B6401ResLineOrd B6402MissedFibres
open B6407OffPlaneTangent B6401ListAndMCA P64LineOrder

theorem shiftD (x y:K) (G:BiPoly K) :
    dXBi (shiftBi x y G)=shiftBi x y (dXBi G) ∧
    (shiftBi x y G).derivative=shiftBi x y G.derivative := by
  let e:=compRingHom (C x+X)
  have f:dXBi (G.map e)=(dXBi G).map e := by
    apply Polynomial.ext
    intro j
    rw [coeff_dXBi,coeff_map,coeff_map,coeff_dXBi]
    change derivative ((G.coeff j).comp (C x+X))=_
    simp [derivative_comp,e]
  unfold shiftBi
  constructor
  · rw [dcomp,f,dXBi_add,dxC,derivative_C,map_zero,dxX,zero_add,mul_zero,add_zero]
  · simp [derivative_comp,derivative_map]

theorem shifts47 (F G:ContactPoly K) (x y:K) (s:ℕ)
    (lin:F.natDegree≤1) (gdeg:G.natDegree≤ s) (ev:s%2=0)
    (inv:contactDeriv F=0) (ginv:contactDeriv G=0) :
    let f:=shiftBi x y (F.coeff 0)
    let h:=shiftBi x y (F.coeff 1)
    let R:=shiftBi x y (resultant F G 1 s)
    dXBi f=0 ∧ h.derivative=0 ∧ f.derivative=dXBi h ∧ h*dXBi R=f*R.derivative := by
  have a : dXBi (F.coeff 0)=0 := by
    simpa [coeff_contactDeriv] using congrArg (fun p:ContactPoly K=>p.coeff 0) inv
  have b : dXBi (F.coeff 1)+(F.coeff 0).derivative=0 := by
    simpa [coeff_contactDeriv] using congrArg (fun p:ContactPoly K=>p.coeff 1) inv
  have c : (F.coeff 1).derivative=0 := by
    have e:=coeff_eq_zero_of_natDegree_lt (show F.natDegree<2 by omega)
    have z:dXBi (0:BiPoly K)=0:=by ext j; simp [coeff_dXBi]
    simpa [coeff_contactDeriv,e,z] using congrArg (fun p:ContactPoly K=>p.coeff 2) inv
  have t : (s:BiPoly K)=0 := (CharP.cast_eq_zero_iff _ 2 s).mpr (Nat.dvd_of_mod_eq_zero ev)
  have r:=resultant_flow F G s lin gdeg inv ginv
  rw [flow,t,zero_mul,zero_mul] at r
  have eq {p q:BiPoly K} (l:p+q=0) : p=q := by
    have v:=eq_neg_of_add_eq_zero_left l
    rw [v,CharTwo.neg_eq]
  have z:shiftBi x y 0=0:=by simp [shiftBi]
  dsimp only
  simp only [(shiftD x y _).1,(shiftD x y _).2,a,c,z,eq b,←shiftBi_mul,eq r,and_self]


noncomputable def sd47 (x:K) (y:K[X]) (z:K) (F:BiPoly (K[X])) : BiPoly K :=
  (lineShiftHom x y F).map (mapRingHom (evalRingHom z))

theorem sd_coeff (x:K) (y:K[X]) (z:K) (F:BiPoly (K[X])) :
    ((sd47 x y z F).coeff 0).coeff 0=(((lineShiftHom x y F).coeff 0).coeff 0).eval z := by
  simp [sd47,coeff_map]

theorem sd_F (x:K) (y:K[X]) (z:K) (F:ContactPoly (K[X])) (j:ℕ) :
    sd47 x y z (F.coeff j)=shiftBi x (y.eval z) ((evalZContact F z).coeff j) := by
  rw [sd47,lineShiftHom_apply,evalZContact,coeff_map]
  exact seed_line_shift _ x y z

theorem sd_R (x:K) (y:K[X]) (z:K) (F G:ContactPoly (K[X])) (s:ℕ) :
    sd47 x y z (resultant F G 1 s)=
      shiftBi x (y.eval z) (resultant (evalZContact F z) (evalZContact G z) 1 s) := by
  let e:=mapRingHom (mapRingHom (evalRingHom z))
  have r:=resultant_map_map F G 1 s e
  rw [sd47,lineShiftHom_apply]
  change evalZBiPoly (lineShift (resultant F G 1 s) x y) z=shiftBi x (y.eval z) (resultant (F.map e) (G.map e) 1 s)
  rw [seed_line_shift,r]
  rfl

theorem sd_e (x y:K) (P:K[X]) (G:BiPoly K) :
    (shiftBi x y G).eval (P.comp (C x+X)-C y)=(G.eval P).comp (C x+X) := by
  unfold shiftBi
  rw [eval_comp,eval_add,eval_C,eval_X,add_sub_cancel]
  exact Polynomial.eval_map_apply (f:=compRingHom (C x+X)) (x:=P) (p:=G)

theorem sd_d (G:ContactPoly (K[X])) (z:K) (gi:contactDeriv G=0) :
    contactDeriv (evalZContact G z)=0 := by
  let e:=mapRingHom (evalRingHom z)
  have dx (p:BiPoly (K[X])) : dXBi (p.map e)=(dXBi p).map e := by
    apply Polynomial.ext
    intro j
    rw [coeff_dXBi,coeff_map,coeff_map,coeff_dXBi]
    simp [e,derivative_map]
  apply Polynomial.ext
  intro k
  have v:=congrArg (fun p:ContactPoly (K[X])=>(p.coeff k).map e) gi
  by_cases h:k=0 <;>
    simpa [evalZContact,coeff_contactDeriv,coeff_map,h,dx,derivative_map,e] using v

theorem both47 (F G:ContactPoly (Polynomial K)) (x:K) (y:K[X]) (s d:ℕ)
    (lin:F.natDegree=1) (gdeg:G.natDegree≤ s) (ev:s%2=0)
    (inv:contactDeriv F=0) (ginv:contactDeriv G=0)
    (z:K)
    (hn:((((lineShiftHom x y (F.coeff 1)).coeff 0).coeff 0).eval z)≠0)
    (tests:∀a b:ℕ,a+b< d→
      let A:=((lineShiftHom x y (F.coeff 0)).coeff 0).coeff 0
      let B:=((lineShiftHom x y (F.coeff 1)).coeff 0).coeff 0
      let Q:=lineShiftHom x y (resultant F G 1 s)
      ((((Q.map (mapRingHom (evalRingHom z))).comp
        (X+C (C (A.eval z/B.eval z)*X))).coeff b).coeff (2*a))=0) :
    let f:=sd47 x y z (F.coeff 0)
    let h:=sd47 x y z (F.coeff 1)
    let R:=sd47 x y z (resultant F G 1 s)
    OrdinaryOrder R d ∧ ∀P:K[X],P.eval 0=0→ f.eval P=h.eval P*P.derivative →
      X^(2*d)∣R.eval P := by
  have lf:(evalZContact F z).natDegree≤1:=natDegree_map_le.trans lin.le
  have lg:(evalZContact G z).natDegree≤ s:=natDegree_map_le.trans gdeg
  have j:=shifts47 _ _ x (y.eval z) s lf lg ev (sd_d _ _ inv) (sd_d _ _ ginv)
  dsimp only at j ⊢
  rw [←sd_F,←sd_F,←sd_R] at j
  refine local47 _ _ _ d ?_ j.1 j.2.1 j.2.2.1 j.2.2.2 ?_
  · rwa [sd_coeff]
  · rw [sd_coeff,sd_coeff]
    exact tests

theorem ordinary47 (F G:ContactPoly (Polynomial K)) (x:K) (y:K[X]) (s d:ℕ)
    (lin:F.natDegree=1) (gdeg:G.natDegree≤ s) (ev:s%2=0)
    (inv:contactDeriv F=0) (ginv:contactDeriv G=0)
    (z:K)
    (hn:((((lineShiftHom x y (F.coeff 1)).coeff 0).coeff 0).eval z)≠0)
    (tests:∀a b:ℕ,a+b< d→
      let A:=((lineShiftHom x y (F.coeff 0)).coeff 0).coeff 0
      let B:=((lineShiftHom x y (F.coeff 1)).coeff 0).coeff 0
      let Q:=lineShiftHom x y (resultant F G 1 s)
      ((((Q.map (mapRingHom (evalRingHom z))).comp
        (X+C (C (A.eval z/B.eval z)*X))).coeff b).coeff (2*a))=0) :
    OrdinaryOrder ((lineShiftHom x y (resultant F G 1 s)).map (mapRingHom (evalRingHom z))) d :=
  (both47 F G x y s d lin gdeg ev inv ginv z hn tests).1

theorem fitted47 (F G:ContactPoly (Polynomial K)) (x:K) (y:K[X]) (s d:ℕ)
    (lin:F.natDegree=1) (gdeg:G.natDegree≤ s) (ev:s%2=0)
    (inv:contactDeriv F=0) (ginv:contactDeriv G=0)
    (z:K) (P:K[X]) (onF:evalContact (evalZContact F z) P=0) (fit:P.eval x=y.eval z)
    (hn:((((lineShiftHom x y (F.coeff 1)).coeff 0).coeff 0).eval z)≠0)
    (tests:∀a b:ℕ,a+b< d→
      let A:=((lineShiftHom x y (F.coeff 0)).coeff 0).coeff 0
      let B:=((lineShiftHom x y (F.coeff 1)).coeff 0).coeff 0
      let Q:=lineShiftHom x y (resultant F G 1 s)
      ((((Q.map (mapRingHom (evalRingHom z))).comp
        (X+C (C (A.eval z/B.eval z)*X))).coeff b).coeff (2*a))=0) :
    (X-C x)^(2*d)∣evalContact (evalZContact G z) P := by
  let A:=evalZContact F z
  let B:=evalZContact G z
  have lf:A.natDegree≤1:=natDegree_map_le.trans lin.le
  have lg:B.natDegree≤ s:=natDegree_map_le.trans gdeg
  let Q:=P.comp (C x+X)-C (y.eval z)
  have q:Q.eval 0=0:=by simp [Q,eval_comp,fit]
  have aa : (A.coeff 0).eval P=(A.coeff 1).eval P*P.derivative := by
    have t:=resultant_on_witness A (X:ContactPoly K) P 1 lf (by simp) onF
    simp [resultant_deg1_char2, Finset.sum_range_succ,evalContact] at t
    exact t
  have eq:(sd47 x y z (F.coeff 0)).eval Q=(sd47 x y z (F.coeff 1)).eval Q*Q.derivative := by
    rw [sd_F,sd_F,sd_e,sd_e,aa,mul_comp]
    simp [Q,derivative_comp,A]
  have t:=(both47 F G x y s d lin gdeg ev inv ginv z hn tests).2 Q q eq
  have hc : IsCoprime (X-C x) ((A.coeff 1).eval P) := by
    refine (irreducible_X_sub_C x).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp ?_)
    change ((A.coeff 1).eval P).eval x≠0
    have r := congrArg (fun p:K[X]=>p.eval 0) (sd_e x (y.eval z) P (A.coeff 1))
    change ((shiftBi x _ (A.coeff 1)).eval Q).eval 0=_ at r
    have b (R:BiPoly K) : (R.eval Q).eval 0 = (R.map (evalRingHom 0)).eval (Q.eval 0) :=
      (Polynomial.eval_map_apply (f:=evalRingHom 0) (p:=R) Q).symm
    rw [b,q,←coeff_zero_eq_eval_zero,
      coeff_map,coe_evalRingHom,←coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,add_zero] at r
    unfold A at r ⊢
    rw [←r,←sd_F,sd_coeff]
    exact hn
  rw [sd_R,sd_e] at t
  have ts:=map_dvd (compRingHom (X-C x)) t
  simp only [map_pow,coe_compRingHom,X_comp,comp_assoc,add_comp,C_comp,X_comp,
      add_sub_cancel,comp_X] at ts
  rw [resultant_on_witness A B P s lf lg onF] at ts
  exact hc.pow.dvd_of_dvd_mul_left ts
end
end ProximityPrize.SubmissionBinaryLower.Tangent47
end

section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
open Polynomial B6401KerDOrders B6401ContactKerD B6407Table4Common B6401Params
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open N47 B6407NativePlace.Fourth47 B6407NativePlace.Fourth47.Family47
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority := high) "X" => Polynomial.X
section
noncomputable section
variable {D:KerD45Data}

structure Uniform47 (i:I) (u:K[X]) : Prop where
  un:u≠0
  atx:u.eval (BinaryIRSProfile.domain i)=1
  eig:u.derivative=0
  jet:(X-C (BinaryIRSProfile.domain i))^8∣u-1

theorem uniform47 (i:I) (V:Finset K) (Q:K→ K[X])
    (qn:∀y∈V,(Q y).eval (BinaryIRSProfile.domain i)≠0) :
    ∃u:K[X],Uniform47 i u ∧ ∀y∈V,Q y∣u := by
  let c:=BinaryIRSProfile.domain i
  let w:=∏ y∈V,Q y
  have n:w.eval c≠0:=by
    change evalRingHom c (∏ y∈V,Q y)≠0
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr qn
  have cop:IsCoprime ((X-C c)^8) w :=
    ((irreducible_X_sub_C c).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp n)).pow_left
  obtain ⟨r,s,e⟩:=cop
  have we:(s*w).eval c=1:=by
    have t:=congrArg (fun p:K[X]=>p.eval c) e
    simpa using t
  refine ⟨(s*w)^2,⟨?_,?_,?_,?_⟩,?_⟩
  · have ne:s*w≠0:=by intro z;simp [z] at we
    exact pow_ne_zero 2 ne
  · rw [eval_pow,we,one_pow]
  · rw [sq,derivative_mul,mul_comm (s*w),CharTwo.add_self_eq_zero]
  · exact ⟨-r*(s*w+1),by linear_combination (s*w+1)*e⟩
  · intro j h
    exact dvd_pow (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem Q h) s) (by decide)

def large47 (G:BiPoly K) (u:K[X]) (d:ℕ) : BiPoly L :=
  (S47.sc G u d).map (mapRingHom ι)
abbrev F47 (D:KerD45Data) (u:K[X]) := large47 D.f0 u 5
abbrev H47 (D:KerD45Data) (u:K[X]) := large47 D.f1 u 4

namespace Uniform47
variable {i:I} {u:K[X]} (a:Uniform47 i u)
include a

theorem unit : (u.map ι).eval (x i)=1 := by
  rw [x,Polynomial.eval_map_apply,a.atx,map_one]

theorem scale (D:KerD45Data) :
    resultant (F47 D u) (H47 D u) 5 4=(u.map ι)^20*resultant47 D := by
  have m:=S47.scaled D u 0
  rw [taylor_zero,taylor_zero] at m
  unfold F47 H47 large47
  rw [resultant_map_map,m]
  unfold resultant47 f h
  rw [resultant_map_map,map_mul,map_pow]
  rfl

theorem upper (D:KerD45Data) :
    (F47 D u).natDegree≤5 ∧ (H47 D u).natDegree=4 := by
  constructor
  · apply natDegree_map_le.trans
    unfold S47.sc
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_scaleRoots]
    exact D.f0_natDegree_le
  · unfold H47 large47
    rw [S47.hsc,natDegree_map_eq_of_injective (map_injective ι ι.injective),
      natDegree_scaleRoots,D.f1_natDegree_eq]

theorem res (ct:ChartNative47 D) :
    resultant (F47 D u) (H47 D u) 5 4≠0 ∧
    rootMultiplicity (x i) (resultant (F47 D u) (H47 D u) 5 4)=
      rootMultiplicity (x i) (resultant47 D) := by
  rw [a.scale]
  have n:(u.map ι)^20≠0:=pow_ne_zero _ (by intro e;have j:=a.unit;simp [e] at j)
  have w:=mul_ne_zero n (show resultant47 D≠0 from ct.rn)
  have t:¬IsRoot ((u.map ι)^20) (x i):=by simp [IsRoot,eval_pow,a.unit]
  rw [rootMultiplicity_mul w,rootMultiplicity_eq_zero t,zero_add]
  exact ⟨w,rfl⟩

end Uniform47


theorem scale_lift47 (D:KerD45Data) (b P Q:K[X]) :
    liftC D (b*P) (b*Q)=b^6*liftC D P Q := by
  have f:liftF D (b*P) (b*Q)=b^5*liftF D P Q:=by unfold liftF;ring
  have h:liftH D (b*P) (b*Q)=b^4*liftH D P Q:=by unfold liftH;ring
  have w:(b*P).derivative*(b*Q)+b*P*(b*Q).derivative=b^2*(P.derivative*Q+P*Q.derivative) := by
    rw [derivative_mul,derivative_mul]
    have two:(2:K[X])=0:=CharP.cast_eq_zero _ 2
    linear_combination (P*Q*b*b.derivative)*two
  rw [liftC,liftC,f,h,w]
  ring

namespace Uniform47
variable {i:I} {u:K[X]} (a:Uniform47 i u)
include a

theorem sect {Q P b:K[X]} (e:u=Q*b) (g:liftC D P Q=0 ∧ liftH D P Q≠0) :
    let zz:=(b*P).map ι
    (F47 D u).eval zz=(H47 D u).eval zz*zz.derivative ∧
    (H47 D u).eval zz≠0 ∧
    rootMultiplicity (x i) ((H47 D u).eval zz)=rootMultiplicity (x i) ((liftH D P Q).map ι) := by
  have c:liftC D (b*P) u=0:=by rw [e,mul_comm Q,scale_lift47,g.1,mul_zero]
  have h:liftH D (b*P) u=b^4*liftH D P Q:=by rw [e];unfold liftH;ring
  have v:liftF D (b*P) u=liftH D (b*P) u*(b*P).derivative:=by
    rw [liftC,a.eig,mul_zero,add_zero] at c
    apply mul_left_cancel₀ a.un
    rw [show u*(liftH D (b*P) u*(b*P).derivative)=(b*P).derivative*u*liftH D (b*P) u by ring]
    rw [eq_neg_of_add_eq_zero_left c,CharTwo.neg_eq]
  have ev: (b.map ι).eval (x i)≠0:=by
    intro z
    have :=a.unit
    rw [e,Polynomial.map_mul,eval_mul,z,mul_zero] at this
    exact zero_ne_one this
  have bn:b.map ι≠0:=by intro z;simp [z] at ev
  have gn:(liftH D P Q).map ι≠0:=by
    intro z
    exact g.2 ((Polynomial.map_injective ι ι.injective) (by rwa [Polynomial.map_zero]))
  have t:=mul_ne_zero (pow_ne_zero 4 bn) gn
  have z:¬IsRoot ((b.map ι)^4) (x i):=by rw [IsRoot,eval_pow];exact pow_ne_zero _ ev
  dsimp only [F47,H47,large47]
  have se (p:BiPoly K) : (p.map (mapRingHom ι)).eval ((b*P).map ι)=(p.eval (b*P)).map ι :=
    eval_map_apply (f:=mapRingHom ι) (x:=b*P) (p:=p)
  rw [se,se,S47.fval _ a.un,S47.hval _ a.un,v,h,derivative_map,Polynomial.map_mul,Polynomial.map_mul,
    Polynomial.map_pow,rootMultiplicity_mul t,rootMultiplicity_eq_zero z,zero_add]
  exact ⟨rfl,t,rfl⟩
end Uniform47

end
end
section
noncomputable section
variable {D:KerD45Data}

theorem scale_coeff47 {p:BiPoly K} {d:ℕ} (a:K[X]) (k:p.natDegree≤ d) (j:ℕ) :
    (S47.sc p a d).coeff j=p.coeff j*a^(d-j) := by
  rw [S47.sc,coeff_C_mul,coeff_scaleRoots]
  by_cases h:p.natDegree< j
  · rw [coeff_eq_zero_of_natDegree_lt h,zero_mul,mul_zero,zero_mul]
  rw [mul_left_comm,←pow_add,show d-p.natDegree+(p.natDegree-j)=d-j by omega]

theorem pow_mod47 {a b:K[X]} (w:a∣b-1) (k:ℕ) : a∣b^k-1 := by
  induction k with
  | zero=>simp
  | succ k ih=>
    rw [pow_succ,show b^k*b-1=(b^k-1)*b+(b-1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left ih _) w

namespace Uniform47
variable {i:I} {u:K[X]} (e:Uniform47 i u)
include e

theorem close {p:BiPoly K} {d:ℕ} (k:p.natDegree≤ d) (c:L) :
    C ((X:L[X])^8) ∣ shiftBi (x i) c (large47 p u d)-shiftBi (x i) c (p.map (mapRingHom ι)) := by
  let m:=(X-C (BinaryIRSProfile.domain i))^8
  have v:C m∣S47.sc p u d-p := by
    refine (C_dvd_iff_dvd_coeff _ _).mpr ?_
    intro j
    rw [coeff_sub,scale_coeff47 _ k,show p.coeff j*u^(d-j)-p.coeff j=p.coeff j*(u^(d-j)-1) by ring]
    exact dvd_mul_of_dvd_right (pow_mod47 e.jet _) _
  obtain ⟨r,h⟩:=v
  let z:=mapRingHom ι
  have t:shiftBi (x i) c ((C m).map z)=C ((X:L[X])^8) := by
    rw [Polynomial.map_C,shiftBi_C]
    simp [m,z,x,sub_comp,pow_comp]
  refine ⟨shiftBi (x i) c (r.map z),?_⟩
  rw [←t,←shiftBi_mul,←Polynomial.map_mul,←h,Polynomial.map_sub]
  unfold large47 shiftBi
  rw [Polynomial.map_sub,sub_comp]

end Uniform47
variable {p q r s:BiPoly L}
def Near47 (p q:BiPoly L) := C ((X:L[X])^8) ∣ p-q
theorem Near47.ord {m:ℕ} (e:Near47 p q) (k:m≤8) :
    OrdinaryOrder p m ↔ OrdinaryOrder q m := by
  have eq (a b:ℕ) (g:a+b< m) : (p.coeff b).coeff a=(q.coeff b).coeff a := by
    have d:=(C_dvd_iff_dvd_coeff _ _).mp e b
    rw [coeff_sub] at d
    exact sub_eq_zero.mp (by rw [←coeff_sub];exact X_pow_dvd_iff.mp d _ (by omega))
  exact ⟨fun h a b l=>by rw [←eq a b l];exact h a b l,
    fun h a b l=>by rw [eq a b l];exact h a b l⟩

theorem Near47.res (e:Near47 p q) : residue p=residue q := by
  obtain ⟨t,a⟩:=e
  rw [←sub_eq_zero, residue,residue,←Polynomial.map_sub,a]
  simp

theorem Near47.corr (e:Near47 p q) (b:Near47 r s) : Near47 (corrected p r) (corrected q s) := by
  unfold Near47 corrected
  rw [show C (X:L[X])*p+X*r-(C (X:L[X])*q+X*s)=C (X:L[X])*(p-q)+X*(r-s) by ring]
  exact dvd_add (dvd_mul_of_dvd_right e _) (dvd_mul_of_dvd_right b _)

theorem Uniform47.near {i:I} {u:K[X]} (e:Uniform47 i u) (D:KerD45Data) (c:L) :
    Near47 (shiftBi (x i) c (F47 D u)) (shiftBi (x i) c (f D)) ∧
    Near47 (shiftBi (x i) c (H47 D u)) (shiftBi (x i) c (h D)) :=
    ⟨e.close D.f0_natDegree_le _,e.close D.f1_natDegree_eq.le _⟩

end
end
section
noncomputable section
variable {D:KerD45Data}

theorem three_equations47 {A:Type*} [Field A] [CharP A 2] (p q:BiPoly A)
    (pa:∀j,(p.coeff (2*j)).derivative=0)
    (pb:∀j,p.coeff (2*j+1)=(q.coeff (2*j)).derivative)
    (qa:∀j,q.coeff (2*j+1)=0) :
    dXBi p=0 ∧ q.derivative=0 ∧ p.derivative=dXBi q := by
  have two:(2:A[X])=0:=CharP.cast_eq_zero _ 2
  have even (j:ℕ) : ((↑(2*j):A[X])+1)=1:=by rw [Nat.cast_mul,Nat.cast_ofNat,two,zero_mul,zero_add]
  have odd (j:ℕ) : ((↑(2*j+1):A[X])+1)=0:=by rw [Nat.cast_add,Nat.cast_one,even,one_add_one_eq_two,two]
  refine ⟨?_,?_,?_⟩
  · apply Polynomial.ext
    intro j
    rw [coeff_dXBi,coeff_zero]
    rcases Nat.even_or_odd j with ⟨m,e⟩|⟨m,e⟩
    · rw [e,←two_mul,pa]
    · rw [e,pb]
      apply Polynomial.ext
      intro i
      rw [coeff_zero,coeff_derivative,coeff_derivative]
      have k:(↑(i+1):A)+1=(i:A):=by
        rw [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two,CharTwo.two_eq_zero,add_zero]
      rw [k,mul_assoc]
      have z:(i:A)*(i+1)=0:=by
        rw [←Nat.cast_succ,←Nat.cast_mul]
        apply (CharP.cast_eq_zero_iff A 2 _).mpr
        rcases Nat.even_or_odd i with ⟨m,w⟩|⟨m,w⟩ <;> rw [w]
        · exact dvd_mul_of_dvd_left (by rw [←two_mul];exact dvd_mul_right _ _) _
        · exact dvd_mul_of_dvd_right (show 2∣2*m+1+1 by omega) _
      rw [z,mul_zero]
  · apply Polynomial.ext
    intro j
    rw [coeff_zero,coeff_derivative]
    rcases Nat.even_or_odd j with ⟨m,e⟩|⟨m,e⟩
    · rw [e,←two_mul,qa,zero_mul]
    · rw [e,odd,mul_zero]
  · apply Polynomial.ext
    intro j
    rw [coeff_dXBi,coeff_derivative]
    rcases Nat.even_or_odd j with ⟨m,e⟩|⟨m,e⟩
    · rw [e,←two_mul,pb,even,mul_one]
    · rw [e,odd,mul_zero,qa,derivative_zero]

theorem Native_eq47 (D:KerD45Data) (j:ℕ) :
    D.f0.coeff (2*j+1)=(D.f1.coeff (2*j)).derivative ∧
    (D.f0.coeff (2*j)).derivative=0 ∧ D.f1.coeff (2*j+1)=0 := by
  have t:=shiftDerivative47 D 0 0 j
  have r:D.f1.coeff (2*j+1)=0:=by
    rw [D.f1_eq_sum,finsetSum_coeff]
    exact Finset.sum_eq_zero fun k _=>by rw [coeff_C_mul_X_pow,if_neg (by omega)]
  have z (p:BiPoly K) : shiftBi 0 0 p=p := by
    have e:compRingHom (X:K[X])=RingHom.id _:=by ext <;> simp
    simp [shiftBi,e]
  rw [z,z] at t
  exact ⟨t.1,t.2,r⟩


structure Parity47 (p q:BiPoly L) : Prop where
  hodd:∀j,j%2=1→ q.coeff j=0
  fodd:∀i j,i%2=1→ j%2=1→(p.coeff j).coeff i=0
  fe:∀j,p.coeff (2*j+1)=(q.coeff (2*j)).derivative
  ec:∀j,(p.coeff (2*j)).derivative=0

theorem ofFlow47 (p q:BiPoly L) (dx:dXBi p=0) (hy:q.derivative=0)
    (fy:p.derivative=dXBi q) : Parity47 p q := by
  have n (j:ℕ) : ((↑(2*j):L[X])+1)=1:=by
    rw [Nat.cast_mul,Nat.cast_ofNat,CharTwo.two_eq_zero,zero_mul,zero_add]
  have z (j:ℕ) : (p.coeff j).derivative=0:=by rw [←coeff_dXBi,dx,coeff_zero]
  refine ⟨?_,?_,?_,fun j=>z _⟩
  · intro j o
    obtain ⟨m,rfl⟩ : ∃m:ℕ,j=2*m+1:=⟨j/2,by omega⟩
    have r:=congrArg (fun r:BiPoly L=>r.coeff (2*m)) hy
    simpa only [coeff_derivative,n,mul_one,coeff_zero] using r
  · intro i j o _
    obtain ⟨m,rfl⟩ : ∃m:ℕ,i=2*m+1:=⟨i/2,by omega⟩
    have r:=congrArg (fun r:L[X]=>r.coeff (2*m)) (z j)
    simpa only [coeff_derivative,Nat.cast_mul,Nat.cast_ofNat,CharTwo.two_eq_zero,zero_mul,zero_add,
      mul_one,coeff_zero] using r
  · intro j
    rw [←coeff_dXBi,←fy,coeff_derivative,n,mul_one]

theorem Uniform47.parity {i:I} {u:K[X]} (e:Uniform47 i u) (D:KerD45Data) (c:L) :
    Parity47 (shiftBi (x i) c (F47 D u)) (shiftBi (x i) c (H47 D u)) := by
  have pow (n:ℕ) : derivative (u^n)=0:=by simp [derivative_pow,e.eig]
  have v:dXBi (F47 D u)=0 ∧ (H47 D u).derivative=0 ∧ (F47 D u).derivative=dXBi (H47 D u):=by
    apply three_equations47
    · intro j
      rw [F47,large47,coeff_map,scale_coeff47 _ D.f0_natDegree_le,coe_mapRingHom,
        derivative_map,derivative_mul,(Native_eq47 D j).2.1,pow]
      simp
    · intro j
      rw [F47,H47,large47,large47,coeff_map,coeff_map,scale_coeff47 _ D.f0_natDegree_le,
        scale_coeff47 _ D.f1_natDegree_eq.le,coe_mapRingHom,derivative_map,
        derivative_mul,(Native_eq47 D j).1,pow,mul_zero,add_zero,show 5-(2*j+1)=4-2*j by omega]
    · intro j
      rw [H47,large47,coeff_map,scale_coeff47 _ D.f1_natDegree_eq.le,(Native_eq47 D j).2.2,zero_mul,map_zero]
  have z:shiftBi (x i) c 0=0:=by simp [shiftBi]
  apply ofFlow47
  · rw [(Tangent47.shiftD _ _ _).1,v.1,z]
  · rw [(Tangent47.shiftD _ _ _).2,v.2.1,z]
  · rw [(Tangent47.shiftD _ _ _).2,(Tangent47.shiftD _ _ _).1,v.2.2]


theorem Uniform47.force {i:I} {u:K[X]} (e:Uniform47 i u) (ct:ChartNative47 D) (k:D.k i=3)
    (P:L[X]) (g:(F47 D u).eval P=(H47 D u).eval P*P.derivative) :
    P.eval (x i)=y D i := by
  have b:D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
      D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0 := by
    by_contra! h
    have a:residue (sh D i)=0:=by
      rw [shMap,resMap47,shifted_fibre,h.2]
      simp
    apply ct.fr i a
    rw [sfMap,resMap47,shifted_fibre,h.1]
    simp
  obtain ⟨zero,sz,mono⟩:=thirdBase47 D i k b
  let r:=taylor (x i) P-C (y D i)
  have w (p:BiPoly L) :
      (residue (shiftBi (x i) (y D i) p)).eval (r.eval 0)=(p.eval P).eval (x i):=by
    rw [←eval_residue]
    unfold r
    rw [shifted_eval,taylor_eval,zero_add]
  have he:=w (H47 D u)
  have fe:=w (F47 D u)
  rw [(e.near D (y D i)).2.res] at he
  rw [(e.near D (y D i)).1.res] at fe
  change (residue (sh D i)).eval _=_ at he
  change (residue (sf D i)).eval _=_ at fe
  rw [shMap,resMap47,zero,Polynomial.map_zero,eval_zero] at he
  rw [sfMap,resMap47,mono,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,
    Polynomial.map_X,eval_mul,eval_C,eval_pow,eval_X,g,eval_mul,←he,zero_mul] at fe
  have v:=(mul_eq_zero.mp fe).resolve_left ((map_ne_zero_iff ι ι.injective).mpr sz)
  apply sub_eq_zero.mp
  have vr:r.eval 0=0:=by by_contra hn;exact pow_ne_zero 5 hn v
  simpa [r,taylor_eval] using vr

end
end
section
noncomputable section
variable {D:KerD45Data}
set_option maxRecDepth 18000
structure ScaledCell47 (D:KerD45Data) (i:I) (u:K[X]) (B:ℕ) (d:Deck L) (c:ℕ) : Prop where
  spend : d.cost+3104700318*zero D i+1065256734*one D i ≤
    9425^2*rootMultiplicity (x i) (resultant47 D)+3997485086+3426426789*three D i+
      200000*c
  mark : i∈regular D → [y D i]∈d.keys ∧ d.wt [y D i]=70531
  earn : ∀ P:L[X], (H47 D u).eval P≠0 → (F47 D u).eval P=(H47 D u).eval P*P.derivative → rootMultiplicity (x i) ((H47 D u).eval P) ≤ B →
    9425*rootMultiplicity (x i) ((H47 D u).eval P)+42256*hit D P i+10619*three D i+c ≤
      d.reward (taylor (x i) P) ∧
    d.count (taylor (x i) P)+2*hit D P i ≤
      rootMultiplicity (x i) ((H47 D u).eval P)+4*(zero D i+one D i+exceptional D i)


theorem Uniform47.cell0 {i:I} {u:K[X]} (e:Uniform47 i u) (ct:ChartNative47 D) (k:D.k i≤3) (B:ℕ) (lo:D.k i≤1) :
    ∃d c,ScaledCell47 D i u B d c := by
  obtain ⟨fc,hc⟩:=e.upper D
  obtain ⟨rn,rr⟩:=e.res ct
  have p:=e.parity D (y D i)
  obtain ⟨nf,nh⟩:=e.near D (y D i)
  have ko:=nf.corr nh
  have prim:=ct.prim (x i)
  rw [←(e.near D 0).1.res,←(e.near D 0).2.res] at prim
  · obtain ⟨m,shape,fo,ho,exactm⟩:=ct.low i lo
    obtain ⟨d,c,r⟩:=finite_low_deck47 B _ _ _ _ fc hc prim rn (D.k i) m lo shape
      ((nf.ord (by omega:m≤8)).mpr fo) ((nh.ord (by omega:m≤8)).mpr ho)
      (exactm.imp (fun t o=>t ((nf.ord (by omega)).mp o)) (fun t o=>t ((nh.ord (by omega)).mp o)))
      p.hodd p.fodd
    rw [rr] at c
    have k2:D.k i≠2:=by omega
    have k3:¬3≤ D.k i:=by omega
    refine ⟨d,0,?_,?_,?_⟩
    · simp only [zero,one,three,flag,k3,if_false]
      split_ifs at * <;> omega
    · exact fun b=>False.elim (k2 (Finset.mem_filter.mp b).2.1)
    · intro P pn eq cap
      obtain ⟨g,b⟩:=r P pn eq cap
      simp only [hit,zero,one,three,exceptional,flag,k2,k3,false_and,if_false]
      split_ifs at * <;> omega

theorem Uniform47.cell1 {i:I} {u:K[X]} (e:Uniform47 i u) (ct:ChartNative47 D) (k:D.k i≤3) (B:ℕ) (k2:D.k i=2) :
    ∃d c,ScaledCell47 D i u B d c := by
  obtain ⟨fc,hc⟩:=e.upper D
  obtain ⟨rn,rr⟩:=e.res ct
  have p:=e.parity D (y D i)
  obtain ⟨nf,nh⟩:=e.near D (y D i)
  have ko:=nf.corr nh
  have prim:=ct.prim (x i)
  rw [←(e.near D 0).1.res,←(e.near D 0).2.res] at prim
  · obtain ⟨fib,fo,ho,ko',ex⟩:=ct.two i k2
    have H3:=(nh.ord (m:=3) (by decide)).mpr ho
    have K5:=(ko.ord (m:=5) (by decide)).mpr ko'
    by_cases v:a D i=0
    · have h0:residue (sh D i)=0:=by rw [fib,v,map_zero]
      have h1:=ct.fr i h0
      obtain ⟨d,c,_,sp,r⟩:=exception_sharp47 B _ _ _ _ fc hc rn
        (nh.res.trans h0) (by rw [nf.res];exact h1) ((nf.ord (by decide:3≤8)).mpr fo) H3 K5
        (ex.imp (fun t o=>t ((nf.ord (by decide)).mp o)) (fun t o=>t ((nh.ord (by decide)).mp o)))
        p.hodd p.fe p.ec
      rw [rr] at sp
      refine ⟨d,c,?_,?_,?_⟩
      · simp only [zero,one,three,flag,k2]
        split_ifs at * <;> omega
      · exact fun b=>False.elim ((Finset.mem_filter.mp b).2.2 v)
      · intro P pn eq cap
        obtain ⟨g,b⟩:=r P pn eq cap
        have eh:exceptional D i=1:=if_pos ⟨k2,v⟩
        simp only [hit,zero,one,three,eh,flag,k2]
        split_ifs at * <;> omega
    · obtain ⟨d,c,key,wt,r⟩:=regular_deck47 B _ _ _ _ _ fc hc v rn H3 K5 (nh.res.trans fib)
      rw [rr] at c
      refine ⟨d,0,?_,fun _=>⟨key,wt⟩,?_⟩
      · simp only [zero,one,three,flag,k2]
        split_ifs at * <;> omega
      · intro P pn eq cap
        obtain ⟨g,b⟩:=r P pn eq cap
        have eh:exceptional D i=0:=if_neg (fun m=>v m.2)
        simp only [hit,zero,one,three,eh,flag,k2]
        split_ifs at * <;> omega

private theorem third_cost47X (d n:ℕ) (c:d≤9425^2*n+7423911875) :
  d+3104700318*0+1065256734*0 ≤ 9425^2*n+3997485086+3426426789*1+200000*0 := by
    simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one,Nat.add_assoc]
    exact c
private theorem third_reward47X (n r b:ℕ) (r0:9425*n+42256+10619≤ r) (k:b+2≤ n) :
  9425*n+42256*1+10619*1+0≤ r ∧ b+2*1≤ n+4*(0+0+0):=by omega

theorem Uniform47.cell2 {i:I} {u:K[X]} (e:Uniform47 i u) (ct:ChartNative47 D) (k:D.k i≤3) (B:ℕ) (lo:¬ D.k i≤1) (k2:D.k i≠2) :
    ∃d c,ScaledCell47 D i u B d c := by
  obtain ⟨fc,hc⟩:=e.upper D
  obtain ⟨rn,rr⟩:=e.res ct
  have p:=e.parity D (y D i)
  obtain ⟨nf,nh⟩:=e.near D (y D i)
  have ko:=nf.corr nh
  have prim:=ct.prim (x i)
  rw [←(e.near D 0).1.res,←(e.near D 0).2.res] at prim
  · have k3:D.k i=3:=by omega
    obtain ⟨ho,he,ko'⟩:=ct.three i k3
    obtain ⟨d,c,r⟩:=third_deck47 B _ _ _ _ fc hc rn
      ((nh.ord (by decide:5≤8)).mpr ho) (fun v=>he ((nh.ord (by decide)).mp v))
      ((ko.ord (by decide:7≤8)).mpr ko')
    rw [rr] at c
    refine ⟨d,0,?_,?_,?_⟩
    · have zz:zero D i=0:=if_neg (by omega)
      have oo:one D i=0:=if_neg (by omega)
      have tt:three D i=1:=if_pos k3.ge
      rw [zz,oo,tt]
      exact third_cost47X _ _ c
    · exact fun b=>False.elim (k2 (Finset.mem_filter.mp b).2.1)
    · intro P pn eq cap
      have ft:=e.force ct k3 P eq
      obtain ⟨g,b⟩:=r P ft pn eq cap
      have zz:zero D i=0:=if_neg (by omega)
      have oo:one D i=0:=if_neg (by omega)
      have tt:three D i=1:=if_pos k3.ge
      have hh:hit D P i=1:=if_pos ft
      have ee:exceptional D i=0:=if_neg (fun m=>k2 m.1)
      rw [zz,oo,tt,hh,ee]
      exact third_reward47X _ _ _ g b

theorem Uniform47.build {i:I} {u:K[X]} (e:Uniform47 i u) (ct:ChartNative47 D) (k:D.k i≤3) (B:ℕ) :
    ∃d c,ScaledCell47 D i u B d c := by
  by_cases lo:D.k i≤1
  · exact e.cell0 ct k B lo
  by_cases k2:D.k i=2
  · exact e.cell1 ct k B k2
  · exact e.cell2 ct k B lo k2


theorem projective_cell47 {D:KerD45Data} (ct:ChartNative47 D) (i:I) (cap:D.k i≤3)
    (V:Finset K) (P Q:K→ K[X])
    (qn:∀y∈V,(Q y).eval (BinaryIRSProfile.domain i)≠0)
    (g:∀y∈V,liftC D (P y) (Q y)=0 ∧ liftH D (P y) (Q y)≠0) :
    ∃(d:Deck L) (c:ℕ) (u:L[X]) (z:K → Polynomial L), u.eval (x i)=1 ∧
    d.cost+3104700318*zero D i+1065256734*one D i ≤
      9425^2*rootMultiplicity (x i) (resultant47 D)+3997485086+3426426789*three D i+200000*c ∧
    (i∈regular D → [y D i]∈d.keys ∧ d.wt [y D i]=70531) ∧
    ∀j∈V, z j * (Q j).map ι=u*(P j).map ι ∧
      (let m:=rootMultiplicity (x i) ((liftH D (P j) (Q j)).map ι)
       9425*m+42256*hit D (z j) i+10619*three D i+c ≤ d.reward (taylor (x i) (z j)) ∧
       d.count (taylor (x i) (z j))+2*hit D (z j) i ≤ m+4*(zero D i+one D i+exceptional D i)) := by
  obtain ⟨u,e,m⟩:=uniform47 i V Q qn
  choose! b hb using fun j h=>show ∃b,u=Q j*b from m j h
  let w (j:K):=rootMultiplicity (x i) ((liftH D (P j) (Q j)).map ι)
  obtain ⟨d,c,r⟩:=e.build ct cap (V.sup w)
  refine ⟨d,c,u.map ι,fun j=>(b j*P j).map ι,e.unit,r.spend,r.mark,?_⟩
  intro j h
  obtain ⟨eq,n,t⟩:=e.sect (hb j h) (g j h)
  constructor
  · simp only [hb j h,Polynomial.map_mul]
    ring
  · dsimp only
    rw [←t]
    exact r.earn _ n eq (t.le.trans (Finset.le_sup (f:=w) h))

end
end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47
end

section
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000

local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀

open B6430Wall1R
open B6407Prefix
open B6407NativePlace.Fourth47.Family47

section
structure ProjectiveLoss47 (D:KerD45Data) (db dt du ix loss:ℕ) : Prop where
  size : db+dt+du+ix+loss≤9000
  span : 3*(db+dt+ix)+2*loss≤20000
  ha : (D.gj 2).natDegree+4*ix+5242874≤ D.W_F
  hb : (D.gj 1).natDegree+2*ix+2+5242874≤2097152+D.W_F
  ok : 325223020740072-1085524375*((D.W_F:ℤ)-5242874)-3104700318*(D.n0:ℤ)-1065256734*(D.n1:ℤ)+
    1302626789*(D.n3:ℤ)+
    7000000*((B6407H16Total.nativeExceptional D:ℤ)+(D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+
    8223387500*(db:ℤ)+9665000000*(dt:ℤ)+8580000000*(ix:ℤ)+1086000000*((HeightSlack47 D ix:ℤ)+(du:ℤ))+
    8451200000*(loss:ℤ) ≤ 5160000000000



theorem ProjectiveBudget47.loss47 {db dt du ix loss:ℕ}
    (b:ProjectiveBudget47 D db dt du ix loss) : ProjectiveLoss47 D db dt du ix loss := by
  refine ⟨le_trans b.size (by decide),by have:=b.size; omega,b.ha,b.hb,?_⟩
  have bb:=b.ok
  linarith only [bb,Int.natCast_nonneg dt,Int.natCast_nonneg (B6407H16Total.nativeExceptional D)]
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end

section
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

section
theorem move_loss47 {x : ℕ → ℚ} {z : ℚ} (row : DegreeRows x)
    (hz : z ≤ x 8)
    (short39 : 1000*x 1+1310*(2*x 4+x 5) ≤ 299825000+1195*x 6)
    (tight42 : 1000*x 1+1317*(x 4+x 5) ≤ 301000000+1142*x 6)
    (ri : wall1RowI x) (cor : wall1Correction x) (le : lossE x)
    (db dt du ix sl : ℚ) (dn:0≤ db) (tn:0≤ dt) (un:0 ≤ du) (ixn:0 ≤ ix) (sln:0 ≤ sl)
    (ht : z+4*dt ≤ x 8)
    (ha : x 8+4*ix+sl≤ x 1) (hb : x 9+2*ix+sl+2≤ x 1)
    (hm : x 10+4*ix+sl+5≤2*x 1)
    (ar : GrowsMove47 db (2*dt+du) (x 14) ((x 18 - x 19) / 2) (x 10) (x 17 + x 15 - x 19) (x 15 - 2 * x 19)
      (x 4 + x 5) (x 5) (x 6))
    (cheap : evenObjective47 x z < 277188) (ee : ℚ) (en : 0≤ ee)
    (tail : 1000000*x 1+2417031*x 4+1208394*x 5-1109437*x 6-74473*z+23848*ee < 277548000000)
    (loss:ℚ) (ln:0≤ loss) (lm:loss≤ x 4)
    (gate : (x 4≤680 ∧ 100000*x 1+211665*x 4+130422*x 5+295459*loss ≤29987053000+119748*x 6)
      ∨ (680≤ x 4 ∧ 100000*x 1+227771*x 4+130566*x 5+241563*loss ≤29989006000+119716*x 6)) :
    2*(db+dt+ix)+du≤1266 ∧ 325223020740072-1085524375*x 1-3104700318*x 4-1065256734*x 5+
      1302626789*x 6+7000000*(ee+x 4+x 5+x 6)+8223387500*db+9665000000*dt+8580000000*ix+1086000000*(sl+du) +8451200000*loss ≤ 5160000000000 := by
  have sz:=move_area47 row hz short39 tight42 ri cor le db dt du ix sl dn tn un ixn sln ht ha hb hm ar cheap ee en tail
  refine ⟨sz.1,?_⟩
  clear sz
  unfold evenObjective47 at cheap
  have disj := cut_disjunction row
  obtain ⟨n0, n1, n3, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, odd, _, _, _, s⟩ := row
  unfold terminalSmall.Predicate0 at n0
  unfold terminalSmall.Predicate1 at n1
  unfold terminalSmall.Predicate2 at n3
  unfold terminalSmall.Predicate8 at p8
  unfold terminalSmall.Predicate9 at p9
  unfold terminalSmall.Predicate10 at p10
  unfold terminalSmall.Predicate11 at p11
  unfold terminalSmall.Predicate12 at p12
  unfold terminalSmall.Predicate13 at p13
  unfold terminalSmall.Predicate14 at p14
  unfold terminalSmall.Predicate15 at p15
  unfold terminalSmall.Predicate16 at p16
  unfold terminalSmall.Predicate17 at p17
  unfold sRow qDegree at s
  have r : 524288+4*x 6-x 14-x 10-3*(x 4+x 5) ≤ 0 := by linarith only [s, p14, n1]
  have hzt : z ≤ x 1 := hz.trans p9
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold wall1Correction qDegree uDegree yDegree at cor
  unfold lossE at le
  rcases disj with cc | ⟨c, p, bb⟩
  · rcases gate with ⟨g0,g1⟩|⟨g0,g1⟩ <;> cases ar <;> linarith
  · unfold terminalSmall.Predicate33 at c
    unfold terminalSmall.Predicate35 at p
    rcases gate with ⟨g0,g1⟩|⟨g0,g1⟩ <;> cases ar <;> linarith

theorem move_loss_cap47 (cut T₀ U:K[X]) (cn:cut≠0) (tn:T₀≠0) (un:U≠0)
    (input:NativeInputs A r)
    (short39:1000*((D.W_F:ℤ)-5242874)+1310*(2*(D.n0:ℤ)+(D.n1:ℤ))≤299825000+1195*(D.n3:ℤ))
    (tight42:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))≤301000000+1142*(D.n3:ℤ))
    (bad:¬CrossObjective6430 D) (zero:A.secondPhi B=0) (moved:∀data:A.TerminalData B r,ChargeSupport47 data cut (T₀^2*U))
    (ix sl : ℕ)
    (ht : (denominator (D.gj 2)).natDegree+4*T₀.natDegree ≤ (D.gj 2).natDegree)
    (ha : (D.gj 2).natDegree+4*ix+sl+5242874≤ D.W_F)
    (hb : (D.gj 1).natDegree+2*ix+sl+2+5242874≤2097152+D.W_F)
    (hm : spatialDegree (nativeDeterminantValue p q r)+4*(ix:ℤ)+(sl:ℤ)+5≤2*((D.W_F:ℤ)-5242874))
    (tail : 1000000*((D.W_F:ℤ)-5242874)+2417031*(D.n0:ℤ)+1208394*(D.n1:ℤ)-
     1109437*(D.n3:ℤ)-74473*((denominator (D.gj 2)).natDegree:ℤ)+
     23848*(B6407H16Total.nativeExceptional D:ℤ) < 277548000000)
    (loss:ℕ) (lm:loss≤ D.n0)
    (gate : (D.n0≤680 ∧ 100000*((D.W_F:ℤ)-5242874)+211665*(D.n0:ℤ)+130422*(D.n1:ℤ)+295459*(loss:ℤ) ≤29987053000+119748*(D.n3:ℤ))
      ∨ (680≤ D.n0 ∧ 100000*((D.W_F:ℤ)-5242874)+227771*(D.n0:ℤ)+130566*(D.n1:ℤ)+241563*(loss:ℤ) ≤29989006000+119716*(D.n3:ℤ))) :
    2*(cut.natDegree+T₀.natDegree+ix)+U.natDegree≤1266 ∧
    325223020740072-1085524375*((D.W_F:ℤ)-5242874)-3104700318*(D.n0:ℤ)-1065256734*(D.n1:ℤ)+
      1302626789*(D.n3:ℤ)+7000000*((B6407H16Total.nativeExceptional D:ℤ)+
        (D.n0:ℤ)+(D.n1:ℤ)+(D.n3:ℤ))+8223387500*(cut.natDegree:ℤ)+9665000000*(T₀.natDegree:ℤ)+8580000000*(ix:ℤ)+1086000000*((sl:ℤ)+(U.natDegree:ℤ)) +8451200000*(loss:ℤ) ≤ 5160000000000 := by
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

  obtain ⟨ri,cor,le,proof⟩ := (terminal_move_reduction47 cut (T₀^2*U) cn (mul_ne_zero (pow_ne_zero _ tn) un) moved input zero short39 tight42).resolve_left no
  have cheap : evenObjective47 (terminalCoordinates A B r)
      ((denominator (D.gj 2)).natDegree : ℚ) < 277188 :=
    lt_of_not_ge (fun g => no (Or.inr (Or.inr g)))
  obtain ⟨data⟩ := A.native_terminal_data B input.p0 input.bn r input.p2 input.q2 input.r2
    input.Tn zero input.norm input.width
  have rows := native_degree_rows data input
  have hz := reduced_leading_coordinate (A := A) (B := B) (r := r)
  have hshort : let x := terminalCoordinates A B r
                1000*x 1+1310*(2*x 4+x 5) ≤ 299825000+1195*x 6 := by
    have c := Int.cast_le (R:=ℚ).mpr short39
    simp only [terminalCoordinates]
    push_cast at c ⊢
    exact c
  have htight : let x := terminalCoordinates A B r
                1000*x 1+1317*(x 4+x 5) ≤ 301000000+1142*x 6 := by
    have c := Int.cast_le (R:=ℚ).mpr tight42
    simp only [terminalCoordinates]
    push_cast at c ⊢
    exact c

  rw [natDegree_mul (pow_ne_zero _ tn) un,natDegree_pow] at proof
  push_cast at proof
  have d := move_loss47 rows hz hshort htight ri cor le cut.natDegree T₀.natDegree U.natDegree ix sl
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by simp only [terminalCoordinates];exact_mod_cast ht)
    (by simp only [terminalCoordinates];push_cast;have xx:=Nat.cast_le (α:=ℚ) |>.mpr ha;push_cast at xx;linarith only [xx])
    (by simp only [terminalCoordinates];push_cast;have xx:=Nat.cast_le (α:=ℚ) |>.mpr hb;push_cast at xx;linarith only [xx])
    (by simp only [terminalCoordinates];have xx:=Int.cast_le (R:=ℚ) |>.mpr hm;push_cast at xx ⊢;exact xx)
    proof cheap
    (B6407H16Total.nativeExceptional D) (by positivity) (by
      have c := Int.cast_lt (R:=ℚ).mpr tail
      simp only [terminalCoordinates]
      push_cast at c ⊢
      exact c)
    loss (by positivity) (by simp only [terminalCoordinates];exact_mod_cast lm) (by
      simp only [terminalCoordinates]
      rcases gate with ⟨l,h⟩|⟨l,h⟩
      · have d:=Int.cast_le (R:=ℚ) |>.mpr h
        left
        refine ⟨by exact_mod_cast l,?_⟩
        push_cast at d ⊢
        exact d
      · have d:=Int.cast_le (R:=ℚ) |>.mpr h
        right
        refine ⟨by exact_mod_cast l,?_⟩
        push_cast at d ⊢
        exact d)
  obtain ⟨de,dd⟩:=d
  refine ⟨by exact_mod_cast de,?_⟩
  apply (Int.cast_le (R:=ℚ)).mp
  simp only [terminalCoordinates] at dd
  push_cast at dd ⊢
  exact dd
end
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end
