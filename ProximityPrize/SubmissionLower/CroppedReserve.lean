import ProximityPrize.SubmissionLower.Arc025
import ProximityPrize.SubmissionLower.CroppedDifference
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Clipped
section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{ι:Type}{pin msg:ι→k}
variable{μ:ι→ℕ}
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
structure MeterC(b u a w z m e δ:ℕ):Prop where
 size:b≤a
 width:u≤w
 cap:2≤z
 high:∃n,m≤n∧BalancedC (a-b) (w-u) (z-2) n
 localFee:∀j≤b+u,
  cost a w z (m-e*j)≤δ+cost (a-b) (w-u) (z-2) (m-(e+1)*j)

variable{δ:ℕ}

theorem MeterC.fee[CharP k 2130706433](h:MeterC H.totalDegree (Raw.index H) a w z m e δ)
  (hh:H∈box k H.totalDegree (Raw.index H) 2)(hH:Atom R H)(hp:Precision α β H j)(d n:ℕ):
  finrank k ((physical k a w z d n).map
   (modTestC H α β (a-H.totalDegree) (w-Raw.index H) (z-2) (m-e*j)))≤δ:=by
 obtain⟨t,ht,hb⟩:=h.high
 have hh:=modTest_boundC (H:=H) hh
  h.size h.width h.cap hp hb (show m-e*j-j≤t by omega)
  (physical k a w z d n) phys_le
 have hl:=h.localFee j (contact_bound hH hp.divides)
 rw[Nat.succ_mul,←Nat.sub_sub] at hl
 exact Nat.le_of_add_le_add_right (hh.trans hl)


section
def reserveC(pin msg:ι→k)(μ:ι→ℕ)(H:Form k)(a w z d n:ℕ):Submodule k (Form k) where
 carrier:={F | F∈physical k a w z d n∧congruent pin msg μ H F}
 zero_mem':=⟨zero_mem _,fun _=>⟨0,by rw[mul_zero,sub_zero,map_zero];exact dvd_zero _⟩⟩
 add_mem':=by
  rintro F G ⟨hF,h₁⟩ ⟨hG,h₂⟩
  refine⟨Submodule.add_mem _ hF hG,fun i=> ?_⟩
  obtain⟨F',hf⟩:=h₁ i
  obtain⟨G',hg⟩:=h₂ i
  use F'+G'
  rw[mul_add,add_sub_add_comm,map_add]
  exact dvd_add hf hg
 smul_mem':=by
  rintro c F ⟨hF,hh⟩
  refine⟨Submodule.smul_mem _ _ hF,fun i=> ?_⟩
  obtain⟨G,hg⟩:=hh i
  use c•G
  rw[mul_smul_comm,←smul_sub,AlgHom.map_smul_of_tower,Algebra.smul_def]
  exact dvd_mul_of_dvd_right hg _

theorem in_reserveC:F∈reserveC pin msg μ H a w z d n↔
  F∈physical k a w z d n∧congruent pin msg μ H F:=Iff.rfl

theorem reserve_leC:reserveC pin msg μ H a w z d n≤physical k a w z d n:=
 fun _ hf=>hf.1

instance finite_reserveC:Module.Finite k (reserveC pin msg μ H a w z d n):=
 Submodule.finiteDimensional_of_le reserve_leC

variable[Fintype ι]

theorem reserve_boundC[CharP k 2130706433](h:MeterC H.totalDegree (Raw.index H) a w z m e δ)
  (hh:H∈box k H.totalDegree (Raw.index H) 2)(hH:Raw.Atom R H)(hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144)(d n:ℕ):
  columns a w z d n≤262144*δ+finrank k (reserveC pin msg (fun i=>m-e*μ i) H a w z d n):=by
 let f (i:ι):=modTestC H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (z-2) (m-e*μ i)
 let T (i:ι):=Image (pin i) (m-e*μ i) ⧸ shadowC H (pin i) (msg i)
  (a-H.totalDegree) (w-Raw.index H) (z-2) (m-e*μ i)
 let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
 let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
 have ht:=simultaneous (V:=physical k a w z d n)
  (W:=reserveC pin msg (fun i=>m-e*μ i) H a w z d n) (P:=T) f (by
   intro F hF hh
   refine in_reserveC.mpr ⟨hF,fun i=> ?_⟩
   obtain⟨G,_,hg⟩:=modTest_zeroC.mp (hh i)
   exact⟨G,hg⟩)
 rw[physical_dim] at ht
 refine ht.trans (Nat.add_le_add_right ?_ _)
 rw[←hc,←card_univ,←smul_eq_mul,←sum_const]
 exact sum_le_sum fun i _=>h.fee hh hH (hp i) d n

end

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Aster71.Contact Aster71.Banner MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
section

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)


def rackC(k:Type)[Field k](l a w z:ℕ):=Banner.palette l (box k a w z)

theorem in_rackC:P∈rackC k l a w z↔
  P.natDegree≤l∧ ∀i,P.coeff i∈box k a w z:=mem_palette

theorem rackC_le:rackC k l a w z≤rack k l a w:=
 palette_mono le_rfl (fun _ h=>(caps.mp h).1)

theorem rack_productC(hF:F∈box k b u r)(hP:P∈rackC k l a w z):
  LC F*P∈rackC k l (b+a) (u+w) (r+z):=by
 obtain⟨hd,h⟩:=in_rackC.mp hP
 refine in_rackC.mpr ⟨(Polynomial.natDegree_C_mul_le ..).trans hd,fun i=> ?_⟩
 rw[Polynomial.coeff_C_mul]
 exact product hF (h i)

theorem rack_constC(D:Polynomial k)(hP:P∈rackC k l a w z):
  LC (cc D)*P∈rackC k l a w z:=by
 simpa only[zero_add] using rack_productC (const_box (a:=0) (w:=0) D) hP

theorem rack_cC(hF:F∈box k a w z):LC F∈rackC k 0 a w z:=by
 refine in_rackC.mpr ⟨by simp,fun i=> ?_⟩
 cases i with
 | zero=>rw[Polynomial.coeff_C_zero];exact hF
 | succ i=>rw[Polynomial.coeff_C_succ];exact zero_mem _

theorem rack_xC(hP:P∈rackC k l a w z):P*LV∈rackC k (l+1) a w z:=by
 obtain⟨hd,hf⟩:=in_rackC.mp hP
 refine in_rackC.mpr ⟨(Polynomial.natDegree_mul_le).trans
  (Nat.add_le_add hd Polynomial.natDegree_X_le),fun i=> ?_⟩
 cases i with
 | zero=>rw[Polynomial.coeff_mul_X_zero];exact zero_mem _
 | succ i=>rw[Polynomial.coeff_mul_X];exact hf i

theorem rack_lineC(hP:P∈rackC k l a w z)(A B:Polynomial k):
  P*line A B∈rackC k (l+1) a w z:=by
 have h₁:=rack_constC A (rack_xC hP)
 have h₂:=rack_constC B hP
 rw[Banner.line,mul_add,mul_left_comm P (LC (cc A)) LV,mul_comm P (LC (cc B))]
 have h₃:rackC k l a w z≤rackC k (l+1) a w z:=palette_mono (Nat.le_succ l) le_rfl
 exact Submodule.add_mem _ h₁ (h₃ h₂)

theorem rack_line_powC(hP:P∈rackC k l a w z)(A B:Polynomial k)(i:ℕ):
  P*line A B^i∈rackC k (l+i) a w z:=by
 induction i with
 | zero=>rwa[pow_zero,mul_one,add_zero]
 | succ i ih=>
  rw[pow_succ,←mul_assoc,←Nat.add_assoc]
  exact rack_lineC ih A B

theorem polar_rackC(hP:P∈rackC k l a w z)(A B C D:Polynomial k):
  polar l (line A B) (line C D) P∈rackC k l a w z:=by
 obtain⟨hd,hf⟩:=in_rackC.mp hP
 rw[polar_sum hd]
 refine Submodule.sum_mem _ fun i hi=> ?_
 have hx:=rack_line_powC (rack_line_powC (rack_cC (hf i)) A B i) C D (l-i)
 rwa[zero_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))] at hx

theorem stable_axis(A:Axis k)(P:Labels k)(hp:P∈rackC k l a w z):
  A.swap l P∈rackC k l a w z:=
 polar_rackC hp _ _ _ _

end

section

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)


theorem tag_past(hP:P∈rackC k l a w z)(i:ℕ):
  WeightCap tag z ((Polynomial.taylor (xx 0) P).coeff i):=by
 rw[Polynomial.taylor_coeff,Polynomial.eval_eq_sum,Polynomial.sum_def]
 apply WeightCap.sum
 intro j _
 rw[Polynomial.hasseDeriv_coeff]
 have hf:=(caps.mp ((in_rackC.mp hP).2 (j+i))).2
 have hc:WeightCap tag 0 (((j+i).choose i:ℕ):Form k):=by
  rw[←map_natCast (MvPolynomial.C (σ:=Coord) (R:=Polynomial k))]
  exact WeightCap.const _
 have hv:WeightCap tag 0 (xx 0:Form k):=WeightCap.var 0
 exact((hc.mul hf).mul (hv.pow j)).mono (by omega)

theorem divisible_x3(F:Form k)(D:Polynomial k)(t:ℕ):
  cc D∣(xx 3:Form k)^t*F↔cc D∣F:=by
 constructor
 · intro h
   rw[C_dvd_iff_dvd_coeff] at h ⊢
   intro x
   have hh:=h (Finsupp.single 3 t+x)
   rwa[MvPolynomial.X_pow_eq_monomial,coeff_monomial_mul,one_mul] at hh
 · intro hd;exact dvd_mul_of_dvd_right hd _

theorem pole_raised(S:Labels k)(D:Polynomial k)(b t:ℕ):
  LC (xx 3^t)*S∈atPole D b↔S∈atPole D b:=by
 rw[at_iff,at_iff]
 simp only[Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.coeff_C_mul,
  ←map_pow,divisible_x3]

theorem split_cancellation(hP:P∈rackC k l a w z)
  (he:P-LC (xx 3^(z+1))*S∈atPole D b):P∈atPole D b:=by
 rw[at_iff] at he ⊢
 intro i hi
 have hv:=he i hi
 rw[map_sub,Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.coeff_sub,
  Polynomial.coeff_C_mul,←map_pow,C_dvd_iff_dvd_coeff] at hv
 rw[←map_pow,C_dvd_iff_dvd_coeff]
 intro x
 by_cases ht:x 3≤z
 · specialize hv x
   have hn:¬ Finsupp.single (3:Coord) (z+1)≤x:=by
    intro h
    have hh:=h 3
    simp only[Finsupp.single_eq_same] at hh
    omega
   rw[MvPolynomial.coeff_sub,X_pow_eq_monomial,coeff_monomial_mul',if_neg hn,sub_zero] at hv
   exact hv
 · have hh:x∉((Polynomial.taylor (xx 0) P).coeff i).support:=
    fun hx=>ht (by rw[←tag_eq];exact tag_past hP i x hx)
   rw[notMem_support_iff.mp hh]
   exact dvd_zero _

end

section

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)


open Aster71.Trim

theorem mono_in_box(hx:x∈Contact.entries a w z)(A:Polynomial k):
  MvPolynomial.monomial x A∈box k a w z:=by
 refine mem_box.mpr fun y hy=> ?_
 have he:y=x:=mem_singleton.mp (support_monomial_subset hy)
 rwa[he]

theorem raise_rack(ha:z≤a)(hw:3*z≤w)(hP:P∈rack k l (a-z) (w-3*z)):
  LC (xx 3^z)*P∈rack k l a w:=by
 have hx:Finsupp.single 3 z∈Contact.entries z (3*z) (3*z):=by
  rw[entry,ord_eq,Finsupp.degree_single]
  norm_num[Finsupp.single_apply]
  omega
 have ht:(xx 3:Form k)^z∈box k z (3*z) (3*z):=by
  rw[MvPolynomial.X_pow_eq_monomial]
  exact mono_in_box hx _
 have hd:=rack_product ht hP
 rwa[Nat.add_sub_of_le ha,Nat.add_sub_of_le hw] at hd

theorem const_power(hF:F∈box k a w z)(hi:i≤l):
  LC F*LV^i∈rackC k l a w z:=by
 have hh:LC F*LV^i∈rackC k (0+i) a w z:=by
  clear hi
  induction i with
  | zero=>rw[pow_zero,mul_one];exact rack_cC hF
  | succ i ih=>
   rw[pow_succ,←mul_assoc,←Nat.add_assoc]
   exact rack_xC ih
 exact palette_mono (by omega:0+i≤l) le_rfl hh


def raised(k:Type)[Field k](l a w j:ℕ):Submodule k (Labels k):=
 (rack k l (a-j) (w-3*j)).map (LinearMap.mulLeft k (Polynomial.C ((MvPolynomial.X 3:Form k)^j)))

theorem rack_sum(k:Type)[Field k](l:ℕ)(ha:z+1≤a)(hw:3*(z+1)≤w):
  rack k l a w=rackC k l a w z⊔raised k l a w (z+1):=by
 apply le_antisymm
 · intro P hP
   obtain⟨hd,hf⟩:=in_rack.mp hP
   rw[P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hd)]
   refine Submodule.sum_mem _ fun i hi=> ?_
   have hi':=Nat.le_of_lt_succ (mem_range.mp hi)
   have hh:=hf i
   generalize P.coeff i=F at hh ⊢
   rw[F.as_sum,map_sum,sum_mul]
   refine Submodule.sum_mem _ fun x hx=> ?_
   obtain⟨hd',ho,_⟩:=entry.mp (mem_box.mp hh x hx)
   by_cases ht:x 3≤z
   · exact Submodule.mem_sup_left (const_power
      (mono_in_box (entry.mpr ⟨hd',ho,ht⟩) _) hi')
   · apply Submodule.mem_sup_right
     let y:=Trim.sub3 (z+1) x
     have hxy:Trim.add3 (z+1) y=x:=Trim.add3_sub3 x (by omega)
     have hy:y∈Contact.entries (a-(z+1)) (w-3*(z+1)) (w-3*(z+1)):=by
      have h₁:=Trim.add3_degree y (z+1)
      have h₂:=Trim.add3_order y (z+1)
      rw[hxy] at h₁ h₂
      have:=ord_eq y
      rw[entry]
      omega
     refine⟨_,const_power (mono_in_box hy (F.coeff x)) hi',?_⟩
     rw[LinearMap.mulLeft_apply,←mul_assoc,←Polynomial.C_mul,mul_comm ((MvPolynomial.X 3:Form k)^(z+1)),←monomial_add_single]
     unfold Trim.add3 at hxy
     rw[hxy]
 · refine sup_le rackC_le ?_
   rintro _ ⟨S,hS,rfl⟩
   exact raise_rack ha hw hS

end

section

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)


def shortPole(D:Polynomial k)(l a w z b:ℕ):=
 (rackC k l a w z).map (testPole D b)

def longPole(D:Polynomial k)(l a w z b:ℕ):=
 (raised k l a w z).map (testPole D b)

theorem short_le:shortPole D l a w z b≤poleImage D l a w b:=
 Submodule.map_mono rackC_le

theorem long_le(ha:z≤a)(hw:3*z≤w):longPole D l a w z b≤poleImage D l a w b:=by
 apply Submodule.map_mono
 rintro _ ⟨P,hP,rfl⟩
 exact raise_rack ha hw hP

theorem long_rank(D:Polynomial k)(l a w z b:ℕ):
  finrank k (longPole D l a w z b)=finrank k (poleImage D l (a-z) (w-3*z) b):=by
 let V:=rack k l (a-z) (w-3*z)
 let θ:Labels k →ₗ[k] Labels k:=LinearMap.mulLeft k (LC (xx 3^z))
 let f:=testPole D b
 have h (S:Labels k):(f.comp θ) S=0↔f S=0:=by
  change testPole D b (LC (xx 3^z)*S)=0↔testPole D b S=0
  exact pole_eq_zero.trans ((pole_raised S D b z).trans pole_eq_zero.symm)
 have he:=Contact.same_rank V (f.comp θ) f h
 rw[Submodule.map_comp] at he
 exact he

theorem short_separate(D:Polynomial k)(l a w z b:ℕ):
  Disjoint (shortPole D l a w z b) (longPole D l a w (z+1) b):=by
 rw[Submodule.disjoint_def]
 rintro _ ⟨P,hP,rfl⟩ ⟨_,⟨S,hS,rfl⟩,he⟩
 rw[LinearMap.mulLeft_apply] at he
 rw[pole_eq_zero]
 apply split_cancellation (S:=S) hP
 rw[←pole_eq_zero,map_sub,he,sub_self]

theorem short_rank(hD:0<D.natDegree)(ha:z+1≤a)(hw:3*(z+1)≤w)(l b:ℕ):
  finrank k (poleImage D l a w b)=finrank k (shortPole D l a w z b) +
   finrank k (poleImage D l (a-(z+1)) (w-3*(z+1)) b):=by
 haveI:Module.Finite k (poleImage D l a w b):=pole_finite hD l a w b
 haveI:Module.Finite k (shortPole D l a w z b):=
  Submodule.finiteDimensional_of_le short_le
 haveI:Module.Finite k (longPole D l a w (z+1) b):=
  Submodule.finiteDimensional_of_le (long_le ha hw)
 have hs:poleImage D l a w b =
   shortPole D l a w z b⊔longPole D l a w (z+1) b:=by
  rw[poleImage,rack_sum k l ha hw,Submodule.map_sup];rfl
 rw[hs,add_dim _ _ (short_separate ..),long_rank]

end
end
section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Aster71.Contact Aster71.Banner MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
open Aster71.Biv
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
def mass(a w z:ℕ):=(Contact.entries a w z).card
def degC(a w z:ℕ):= ∑x∈Contact.entries a w z,x.degree
def derC(a w z:ℕ):= ∑x∈Contact.entries a w z,(x 1+x 2+x 3)
def poleC(a w z:ℕ):=poleBox a w-poleBox (a-(z+1)) (w-3*(z+1))

structure Fits(a w z:ℕ):Prop where
 tall:w≤a
 deep:3*(z+1)≤w
 proper:poleFast (a-(z+1)) (w-3*(z+1))≤poleFast a w

theorem Fits.small(h:Fits a w z):w-3*(z+1)≤a-(z+1):=by
 have:=h.tall
 omega

theorem Fits.first(h:Fits a w z):z<a:=by
 have:=h.deep
 have:=h.tall
 omega

theorem Fits.mass_sum(h:Fits a w z):
  sizeBox a w=mass a w z+sizeBox (a-(z+1)) (w-3*(z+1)):=by
 simpa only[sum_const,smul_eq_mul,mul_one,Nat.sub_sub,mass,sizeBox] using
  Trim.entries_split (w:=w) (n:=w-3*(z+1)) (by have:=h.deep;omega) h.first
   (fun _=>(1:ℕ))

theorem Fits.deg_sum(h:Fits a w z):
  degBox a w=degC a w z+(degBox (a-(z+1)) (w-3*(z+1)) +
   (z+1)*sizeBox (a-(z+1)) (w-3*(z+1))):=by
 rw[degBox,Trim.entries_split (w:=w) (n:=w-3*(z+1)) (by have:=h.deep;omega) h.first]
 simp only[Trim.add3_degree,sum_add_distrib,sum_const,smul_eq_mul,Nat.sub_sub,degC,degBox,sizeBox]
 ring

theorem der_raise(x:Shape)(j:ℕ):
  Trim.add3 j x 1+Trim.add3 j x 2+Trim.add3 j x 3=x 1+x 2+x 3+j:=by
 rw[Trim.slot3]
 simp only[Trim.add3,Finsupp.add_apply,Finsupp.single_apply]
 norm_num
 omega

theorem Fits.der_sum(h:Fits a w z):
  derBox a w=derC a w z+(derBox (a-(z+1)) (w-3*(z+1)) +
   (z+1)*sizeBox (a-(z+1)) (w-3*(z+1))):=by
 rw[derBox,Trim.entries_split (w:=w) (n:=w-3*(z+1)) (by have:=h.deep;omega) h.first]
 simp only[der_raise,sum_add_distrib,sum_const,smul_eq_mul,Nat.sub_sub,derC,derBox,sizeBox]
 ring

theorem Fits.pole_sum(h:Fits a w z):
  poleBox a w=poleC a w z+poleBox (a-(z+1)) (w-3*(z+1)):=by
 rw[poleC,pole_fast h.tall,pole_fast h.small,Nat.sub_add_cancel h.proper]

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Aster71.Contact Aster71.Banner MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
section

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)


open Aster71.Biv

theorem rankC(hD:0<D.natDegree)(h:Fits a w z)(ha:a≤b)(hb:b≤l):
  finrank k (shortPole D l a w z b)+D.natDegree*((l+1)*degC a w z)=
   D.natDegree*((l+1)*(b*mass a w z+derC a w z)+poleC a w z):=by
 have hf:=full_rank hD h.tall ha hb
 have ht:=full_rank hD h.small ((Nat.sub_le _ _).trans ha) hb
 rw[short_rank hD h.first h.deep,h.deg_sum,h.mass_sum,h.der_sum,h.pole_sum] at hf
 ring_nf at hf ht ⊢
 omega

def massC(a w z:ℕ):=
 massFast a w-massFast (a-(z+1)) (w-3*(z+1))
def fullC(a w z:ℕ):=
 degFast a w-(degFast (a-(z+1)) (w-3*(z+1)) +
  (z+1)*massFast (a-(z+1)) (w-3*(z+1)))
def partC(a w z:ℕ):=
 derFast a w-(derFast (a-(z+1)) (w-3*(z+1)) +
  (z+1)*massFast (a-(z+1)) (w-3*(z+1)))
def extraC(a w z:ℕ):=
 poleFast a w-poleFast (a-(z+1)) (w-3*(z+1))

theorem Fits.massC(h:Fits a w z):mass a w z=Clipped.massC a w z:=by
 rw[Clipped.massC,←mass_fast h.tall,←mass_fast h.small,h.mass_sum,Nat.add_sub_cancel]

theorem Fits.fullC(h:Fits a w z):degC a w z=Clipped.fullC a w z:=by
 rw[Clipped.fullC,←deg_fast h.tall,←deg_fast h.small,←mass_fast h.small,h.deg_sum,Nat.add_sub_cancel]

theorem Fits.partC(h:Fits a w z):derC a w z=Clipped.partC a w z:=by
 rw[Clipped.partC,←der_fast h.tall,←der_fast h.small,←mass_fast h.small,h.der_sum,Nat.add_sub_cancel]

theorem Fits.extraC(h:Fits a w z):poleC a w z=Clipped.extraC a w z:=by
 rw[Clipped.extraC,poleC,pole_fast h.tall,pole_fast h.small]
theorem linear_lowerC(a w z d n:ℕ):
  n*mass a w z≤Contact.columns a w z d n+d*degC a w z:=by
 rw[mass,mul_comm,←smul_eq_mul,←sum_const,Contact.columns,degC,mul_sum,←sum_add_distrib]
 exact sum_le_sum fun x _=>by omega

theorem linear_exactC(hn:d*a≤n)(w z:ℕ):
  n*mass a w z=Contact.columns a w z d n+d*degC a w z:=by
 rw[mass,mul_comm,←smul_eq_mul,←sum_const,Contact.columns,degC,mul_sum,←sum_add_distrib]
 exact sum_congr rfl fun x hx=>
  (Nat.sub_add_cancel ((Nat.mul_le_mul_left d (Contact.entry.mp hx).1).trans hn)).symm


end

section

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)


theorem stretchC(hh:H∈box k c u 2)(hc:c≤a)(hu:u≤w)(hz:2≤z)
  (hP:P∈rackC k l (a-c) (w-u) (z-2)):LC H*P∈rackC k l a w z:=by
 have hx:=rack_productC hh hP
 rwa[Nat.add_sub_of_le hc,Nat.add_sub_of_le hu,Nat.add_sub_of_le hz] at hx

theorem phys_relax:physical k a w z d n≤physical k a w w d n:=
 fun _ hf=>relax hf

def store(pin msg:ι→k)(μ:ι→ℕ)(H:Form k)(D:Polynomial k)
  (π:Labels k →ₗ[k] Labels k)(l a w z d n:ℕ):=
 curtail (k:=k) (M:=Labels k) (atPole D a)
  (rackC k l (a-H.totalDegree) (w-Raw.index H) (z-2))
  (Banner.palette l (reserveC pin msg μ H a w z d n)) (LinearMap.mulLeft k (LC H)) π

theorem in_store:P∈store pin msg μ H D π l a w z d n↔
  P∈Banner.palette l (reserveC pin msg μ H a w z d n) ∧
   ∃S∈rackC k l (a-H.totalDegree) (w-Raw.index H) (z-2),π P-LC H*S∈atPole D a:=by
 unfold store
 exact in_curtail (M:=Labels k) (atPole D a)
  (rackC k l (a-H.totalDegree) (w-Raw.index H) (z-2))
  (Banner.palette l (reserveC pin msg μ H a w z d n))
  (LinearMap.mulLeft k (LC H)) π P

theorem store_le:store pin msg μ H D π l a w z d n≤Banner.palette l (physical k a w z d n):=
 fun _ hp=>palette_mono le_rfl reserve_leC (in_store.mp hp).1

theorem store_sub:store pin msg μ H D π l a w z d n≤archive pin msg μ H D π l a w d n:=by
 intro P hp
 obtain⟨hP,S,hS,he⟩:=in_store.mp hp
 refine in_archive.mpr ⟨palette_mono le_rfl ?_ hP,S,rackC_le hS,he⟩
 intro F hF
 exact⟨phys_relax hF.1,hF.2⟩

instance store_finite:Module.Finite k (store pin msg μ H D π l a w z d n):=
 Submodule.finiteDimensional_of_le (K:=k) (V:=Labels k) store_sub

theorem short_finite(hD:0<D.natDegree)(l a w z b:ℕ):
  Module.Finite k (shortPole D l a w z b):=by
 haveI:=pole_finite hD l a w b
 exact Submodule.finiteDimensional_of_le (K:=k) short_le

theorem store_rank(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (ha:H.totalDegree≤a)(hw:Raw.index H≤w)(hz:2≤z)
  (ht:H∈box k H.totalDegree (Raw.index H) 2)
  (hp:∀P∈rackC k l a w z,π P∈rackC k l a w z)
  (pin msg:ι→k)(μ:ι→ℕ)(d n:ℕ):
  (l+1)*finrank k (reserveC pin msg μ H a w z d n)+
    finrank k (shortPole D l (a-H.totalDegree) (w-Raw.index H) (z-2) a) ≤
   finrank k (shortPole D l a w z a)+finrank k (store pin msg μ H D π l a w z d n):=by
 have hs:= @curtail_bound k _ (Labels k) _ _ (rackC k l a w z) (atPole D a)
  (rackC k l (a-H.totalDegree) (w-Raw.index H) (z-2))
  (Banner.palette l (reserveC pin msg μ H a w z d n))
 have h₁:=hs (LinearMap.mulLeft k (LC H)) π
 have h₂:=h₁ (short_finite hD l a w z a) (palette_finite (l:=l) (V:=reserveC pin msg μ H a w z d n))
 have h₃:=h₂ (fun P hP=>hp P (palette_mono le_rfl (reserve_leC.trans phys_le) hP))
 have h₄:=h₃ (fun P hP=>stretchC ht ha hw hz hP)
 have h₅:=h₄ (fun P=>pole_cancel (P:=P) (b:=a) hh (Polynomial.ne_zero_of_natDegree_gt hD))
 rw[←palette_dim]
 exact h₅

end

section

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

def creditC(l a w z b u n L h:ℕ):=
 (l+1)*(n*mass a w z+L*mass (a-b) (w-u) (z-2)+131071*degC (a-b) (w-u) (z-2)+
  h*derC (a-b) (w-u) (z-2))+h*poleC (a-b) (w-u) (z-2)

def debitC(l a w z b u n h δ c:ℕ):=
 (l+1)*(n*mass (a-b) (w-u) (z-2)+131071*degC a w z+h*derC a w z+262144*δ+c)+h*poleC a w z


theorem residual_columnsC{L:ℕ}(hn:L+131071*(a-b)≤n)(w z h:ℕ):
  (n+h*a)*mass (a-b) w z =
   columns (a-b) w z (131071+h) (n+h*a-L)+(131071+h)*degC (a-b) w z+L*mass (a-b) w z:=by
 have he:(131071+h)*(a-b)≤n+h*a-L:=by
  rw[add_mul]
  have:=Nat.mul_le_mul_left h (Nat.sub_le a b)
  omega
 rw[←linear_exactC he,←add_mul,Nat.sub_add_cancel (by omega)]

variable[Fintype ι][CharP k 2130706433]

theorem archive_surplusC(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (ha:Fits a w z)(hw:Fits (a-H.totalDegree) (w-Raw.index H) (z-2))(hl:a≤l)
  (ht:H∈box k H.totalDegree (Raw.index H) 2)
  (hp:∀P∈rackC k l a w z,π P∈rackC k l a w z)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hM:MeterC H.totalDegree (Raw.index H) a w z m e δ)
  (hn:altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
  (hg:debitC l a w z H.totalDegree (Raw.index H) n D.natDegree δ c <
   creditC l a w z H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree):
  (l+1)*c+(l+1)*columns (a-H.totalDegree) (w-Raw.index H) (z-2)
   (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
   finrank k (store pin msg (fun i=>m-e*μ i) H D π l a w z (131071+D.natDegree)
    (n+D.natDegree*a)):=by
 let h:=D.natDegree
 let L:=altitude (131071+h) H
 let b:=H.totalDegree
 let u:=Raw.index H
 have h₁:=linear_lowerC a w z (131071+h) (n+h*a)
 have h₂:=residual_columnsC hn (w-u) (z-2) h
 have h₃:=rankC hD ha le_rfl hl
 have h₄:=rankC hD hw (Nat.sub_le _ _) hl
 have h₅:=reserve_boundC hM ht hh hf hc (131071+h) (n+h*a)
 have h₆:=store_rank hh hD hM.size hM.width hM.cap ht hp pin msg (fun i=>m-e*μ i)
  (131071+h) (n+h*a)
 exact paid (l+1) a n L h δ c _ _ _ _ _ _ (mass a w z) (mass (a-b) (w-u) (z-2))
  (degC a w z) (degC (a-b) (w-u) (z-2)) (derC a w z) (derC (a-b) (w-u) (z-2))
  (poleC a w z) (poleC (a-b) (w-u) (z-2)) h₁ h₂ h₃ h₄ h₅ h₆ hg

end

section

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)


def endWeight{B:Type} [CommSemiring B](F:MvPolynomial Coord B):=weightedTotalDegree tag F

theorem endWeight_eq{B:Type} [CommSemiring B](F:MvPolynomial Coord B):
  endWeight F=F.degreeOf 3:=by
 rw[endWeight,weightedTotalDegree,degreeOf_eq_sup]
 simp only[tag_eq]

theorem clipped_box:F∈box k a w z↔
  F.totalDegree≤a∧Raw.index F≤w∧endWeight F≤z:=by
 rw[caps,full_box,endWeight,weightedTotalDegree,Finset.sup_le_iff]
 exact and_assoc

def multipleC(H:Form k)(a w z d n:ℕ):=
 (physical k (a-H.totalDegree) (w-Raw.index H) (z-2) d
  (n-altitude d H)).map (LinearMap.mulLeft k H)

instance multiple_finiteC:Module.Finite k (multipleC H a w z d n):=by
 unfold multipleC
 infer_instance

theorem multiple_dimC(H:Form k)(a w z d n:ℕ):
  finrank k (multipleC H a w z d n) ≤
   columns (a-H.totalDegree) (w-Raw.index H) (z-2) d (n-altitude d H):=by
 rw[←physical_dim k]
 exact Submodule.finrank_map_le ..

theorem factor_physicalC(ht:endWeight H=2)(hF:F∈physical k a w z d n)(hd:H∣F):
  F∈multipleC H a w z d n:=by
 by_cases h₀:F=0
 · rw[h₀]
   exact zero_mem _
 obtain⟨x,hx⟩:=support_nonempty.mpr h₀
 have hn:=(Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
 obtain⟨G,rfl⟩:=hd
 obtain⟨h₁,h₂⟩:=mul_ne_zero_iff.mp h₀
 obtain⟨hb,hh⟩:=(physical_iff hn).mp hF
 rw[clipped_box,totalDegree_mul_of_isDomain h₁ h₂,index_mul h₁ h₂,
  endWeight_eq,degreeOf_mul_eq h₁ h₂,←endWeight_eq H,←endWeight_eq G,ht] at hb
 rw[altitude_mul h₁ h₂] at hh
 refine⟨G,(physical_iff (by omega)).mpr ⟨clipped_box.mpr ⟨by omega,by omega,by omega⟩,by omega⟩,rfl⟩


variable{V:Submodule k (Labels k)}
theorem layer_stopC(htop:endWeight H=2)(hv:V≤Banner.palette l (physical k a w z d n))
  (hh:∀P∈layer V H l a w d n r,LC H∣P):
  finrank k (layer V H l a w d n r)≤(l+1)*columns (a-H.totalDegree)
   (w-Raw.index H) (z-2) d (n-Raw.altitude d H):=by
 have he:layer V H l a w d n r≤Banner.palette l (multipleC H a w z d n):=by
  intro P hP
  obtain⟨hd,hf⟩:=mem_palette.mp (hv hP.1)
  have ht:=(Polynomial.C_dvd_iff_dvd_coeff H P).mp (hh P hP)
  exact mem_palette.mpr ⟨hd,fun i=>factor_physicalC htop (hf i) (ht i)⟩
 refine(Submodule.finrank_mono (R:=k) (M:=Labels k) he).trans ?_
 rw[palette_dim]
 exact Nat.mul_le_mul_left _ (multiple_dimC ..)

end

section

variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)

variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{M:Type} [AddCommGroup M][Module E M]{ρ:Labels k→M}
 {V:Submodule k (Labels k)}{bill:ℕ→ℕ}

variable{cap:ℕ→ Submodule E M}{fees bdr:ℕ→ℕ}

theorem sieveC[Module.Finite k V](hz:faithful H E ρ)(htop:endWeight H=2)(hv:V≤Banner.palette l (physical k a w z d n))
  (h₀:cap 0=⊥)(hc:Monotone cap)
  (hf:∀t,Module.Finite E (cap t))(hm:∀t≤w,finrank E (cap (t+1))=finrank E (cap t)+(l+1)*fees t)
  (hV:∀P∈V,ρ P∈cap (w+1))
  (hg: ∑t∈range (w+1),fees t*bdr t≤c)
  (hp:(l+1)*c+(l+1)*columns (a-H.totalDegree) (w-Raw.index H)
   (z-2) d (n-Raw.altitude d H)<finrank k V):
  ∃t≤w,∃y∈fleet E ρ (layer V H l a w d n (bdr t)),y∈cap (t+1)∧y≠0:=by
 by_contra! hx
 have hr:∀t≤w,Disjoint (fleet E ρ (layer V H l a w d n (bdr t))) (cap (t+1)):=
  fun t ht=>Submodule.disjoint_def.mpr (hx t ht)
 have hs:∀P∈layer V H l a w d n (bdr w),LC H∣P:=
  fun P hP=>zero_factor hz (hx w le_rfl _ (enters hP) (hV P hP.1))
 have hh: ∑r∈range (bdr w),due w (fun t=>(l+1)*fees t) bdr r≤(l+1)*c:=by
  apply(due_total ..).trans
  simp_rw [Nat.mul_assoc]
  rw[←mul_sum]
  exact Nat.mul_le_mul_left _ hg
 have hv':V≤physically k l a w d n:=hv.trans (palette_mono le_rfl phys_relax)
 have hb:=layer_bill (V:=V) (H:=H) (l:=l) (a:=a) (w:=w) (d:=d) (n:=n)
  (bill:=due w (fun t=>(l+1)*fees t) bdr) (m:=bdr w) hz
  (fun r _=>fleet_limit h₀ hc hf hm hV hr r)
 rw[layer_start hv'] at hb
 exact hp.not_ge (hb.trans (Nat.add_le_add hh (layer_stopC htop hv hs)))


end
end
end Aster71.Clipped
end
