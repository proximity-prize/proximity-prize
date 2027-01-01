import ProximityPrize.SubmissionLower.Arc024
import ProximityPrize.SubmissionLower.HingeCrest
import ProximityPrize.SubmissionLower.BevelSpan
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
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
theorem loose_eq:rackC k l a w w=rack k l a w:=rfl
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
     have hxy:Trim.add3 (z+1) y=x:=Trim.nc7k x (by omega)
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
end Aster71.Clipped
end
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace Aster71.Clipped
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
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section BevelShadow
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
def shadowC(H:Form k)(α β:k)(a w z q₀ L₀ m:ℕ):Submodule k (Image α m):=
 (frame k a w z q₀ L₀).map ((channel α β m).comp (LinearMap.mulLeft k H))
def modTestC(H:Form k)(α β:k)(a w z q₀ L₀ m:ℕ):=
 (shadowC H α β a w z q₀ L₀ m).mkQ.comp (channel α β m)
theorem shadow_leC(hb:H∈frame k b u t₀ r₀ L₁)(ha:b≤a)(hw:u≤w)(hz:t₀≤z)(hr:r₀≤q₀)(hL:L₁≤L₀):
  shadowC H α β (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) m≤area α β a w z q₀ L₀ m:=by
 rintro _ ⟨F,hF,rfl⟩
 refine⟨H*F,?_,rfl⟩
 have hg:=product hb hF
 rwa[Nat.add_sub_of_le ha,Nat.add_sub_of_le hw,Nat.add_sub_of_le hz,Nat.add_sub_of_le hr,Nat.add_sub_of_le hL] at hg
theorem modTest_zeroC:modTestC H α β a w z q₀ L₀ m F=0↔
  ∃G∈frame k a w z q₀ L₀,lineX α^m∣tube α β (F-H*G):=by
 rw[modTestC,LinearMap.comp_apply,←LinearMap.mem_ker,Submodule.ker_mkQ]
 constructor
 · rintro ⟨G,hG,he⟩
   refine⟨G,hG,?_⟩
   rw[←channel_zero,map_sub,sub_eq_zero]
   exact he.symm
 rintro ⟨G,hG,he⟩
 rw[←channel_zero,map_sub,sub_eq_zero] at he
 exact⟨G,hG,he.symm⟩
theorem shadow_dimC(hp:Precision α β H j)(a w z q₀ L₀ m:ℕ):
  finrank k (shadowC H α β a w z q₀ L₀ m)=finrank k (area α β a w z q₀ L₀ (m-j)):=by
 apply same_rank
 intro F
 change channel α β m (H*F)=0↔channel α β (m-j) F=0
 rw[channel_zero,channel_zero,hp.cancel]
theorem modTest_boundC[CharP k 2130706433](hb:H∈frame k b u t₀ r₀ L₁)(ha:b≤a)
  (hw:u≤w)(hz:t₀≤z)(hr:r₀≤q₀)(hL:L₁≤L₀)(hp:Precision α β H j)(hB:DoubleCut.BalancedC (a-b) (w-u) (z-t₀) (q₀-r₀) n)(hm:m-j≤n)
  (P:Submodule k (Form k))(hP:P≤frame k a w z q₀ L₀):
  finrank k (P.map (modTestC H α β (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) m))+bill (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) (m-j)
   ≤ bill a w z q₀ L₀ m:=by
 let f:=channel α β m
 let V:=shadowC H α β (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) m
 have hl:V≤(frame k a w z q₀ L₀).map f:=shadow_leC hb ha hw hz hr hL
 have h₁:Module.Finite k ((frame k a w z q₀ L₀).map f):=area_finite
 have hg:=cut_domain _ f _ hl
 rw[show finrank k V=bill (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) (m-j) from
  (shadow_dimC hp _ _ _ _ _ m).trans (rank hB hm α β _)] at hg
 have h₂:Module.Finite k ((frame k a w z q₀ L₀).map (V.mkQ.comp f)):=by
  rw[Submodule.map_comp]
  infer_instance
 change finrank k (P.map (V.mkQ.comp f))+_≤_
 refine(Nat.add_le_add_right (Submodule.finrank_mono (Submodule.map_mono hP)) _).trans ?_
 exact hg.le.trans (area_bound ..)
end Aster71.Bevel
end
end
end BevelShadow
section BevelReserve
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
def volume(a w z q₀ L₀ d n:ℕ):=
 ∑x∈tiles a w z q₀ L₀,(n-d*x.degree)
def stock(k:Type)[Field k](a w l q₀ L₀ d n:ℕ):=
 seriesSpace k (tiles a w l q₀ L₀) (fun x=>n-d*x.degree)
instance stock_finite:Module.Finite k (stock k a w l q₀ L₀ d n):=space_finite
theorem stock_dim(k:Type)[Field k](a w l q₀ L₀ d n:ℕ):
  finrank k (stock k a w l q₀ L₀ d n)=volume a w l q₀ L₀ d n:=series_dim ..
theorem stock_mem:F∈stock k a w l q₀ L₀ d n↔
  ∀x∈F.support,x∈tiles a w l q₀ L₀∧(F.coeff x).natDegree+d*x.degree<n:=by
 rw[stock,series_mem]
 exact forall_congr' fun x=>forall_congr' fun _=>and_congr_right' (by omega)
theorem stock_le:stock k a w l q₀ L₀ d n≤frame k a w l q₀ L₀:=
 fun _ hF=>member.mpr fun x hx=>(stock_mem.mp hF x hx).1
theorem stock_iff(hn:0<n):
  F∈stock k a w z q₀ L₀ d n↔F∈frame k a w z q₀ L₀∧altitude d F<n:=by
 constructor
 · intro h
   refine⟨stock_le h,?_⟩
   have he:altitude d F≤n-1:=by
    refine altitude_iff.mpr fun x hx=> ?_
    have:=(stock_mem.mp h x hx).2
    omega
   omega
 rintro ⟨h₁,h₂⟩
 exact stock_mem.mpr fun x hx=>⟨member.mp h₁ x hx,(ceiling d F x hx).trans_lt h₂⟩
variable{ι:Type}{pin msg:ι→k}
variable{μ:ι→ℕ}
structure MeterC(b u a w z q₀ L₀ t₀ r₀ L₁ m e δ:ℕ):Prop where
 size:b≤a
 width:u≤w
 cap:t₀≤z
 joint:r₀≤q₀
 sloped:L₁≤L₀
 high:∃n,m≤n∧DoubleCut.BalancedC (a-b) (w-u) (z-t₀) (q₀-r₀) n
  /-- The shadow for a given contact order may be computed in a larger frame. -/
 localFee:∀j≤b+u, ∃U,L₀≤U ∧
  bill a w z q₀ U (m-e*j)≤δ+bill (a-b) (w-u) (z-t₀) (q₀-r₀) (U-L₁) (m-(e+1)*j)
variable{δ:ℕ}
theorem MeterC.fee[CharP k 2130706433](h:MeterC H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ)
  (hh:H∈frame k H.totalDegree (Raw.index H) t₀ r₀ L₁)(hH:Atom R H)(hp:Precision α β H j)(d n:ℕ):
  ∃B,finrank k ((stock k a w z q₀ L₀ d n).map
   (modTestC H α β (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) B (m-e*j)))≤δ:=by
 obtain⟨t,ht,hb⟩:=h.high
 obtain⟨U,hu,hl⟩:=h.localFee j (contact_bound hH hp.divides)
 have he:stock k a w z q₀ L₀ d n≤frame k a w z q₀ U:=by
  intro F hF
  obtain⟨hs,hx⟩:=caps.mp (stock_le hF)
  exact caps.mpr ⟨hs,WeightCap.mono hx hu⟩
 refine⟨U-L₁,?_⟩
 have hh:=modTest_boundC (H:=H) hh
  h.size h.width h.cap h.joint (h.sloped.trans hu) hp hb (show m-e*j-j≤t by omega)
  (stock k a w z q₀ L₀ d n) he
 rw[Nat.succ_mul,←Nat.sub_sub] at hl
 exact Nat.le_of_add_le_add_right (hh.trans hl)
section
def reserveC(pin msg:ι→k)(μ:ι→ℕ)(H:Form k)(a w z q₀ L₀ d n:ℕ):Submodule k (Form k) where
 carrier:={F | F∈stock k a w z q₀ L₀ d n∧congruent pin msg μ H F}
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
theorem in_reserveC:F∈reserveC pin msg μ H a w z q₀ L₀ d n↔
  F∈stock k a w z q₀ L₀ d n∧congruent pin msg μ H F:=Iff.rfl
theorem reserve_leC:reserveC pin msg μ H a w z q₀ L₀ d n≤ stock k a w z q₀ L₀ d n:=
 fun _ hf=>hf.1
instance finite_reserveC:Module.Finite k (reserveC pin msg μ H a w z q₀ L₀ d n):=
 Submodule.finiteDimensional_of_le reserve_leC
variable[Fintype ι]
theorem reserve_boundC[CharP k 2130706433](h:MeterC H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ)
  (hh:H∈frame k H.totalDegree (Raw.index H) t₀ r₀ L₁)(hH:Raw.Atom R H)(hp:∀i,Precision (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144)(d n:ℕ):
  volume a w z q₀ L₀ d n≤262144*δ+finrank k (reserveC pin msg (fun i=>m-e*μ i) H a w z q₀ L₀ d n):=by
 choose B hB using fun i=>h.fee hh hH (hp i) d n
 let f (i:ι):=modTestC H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (B i) (m-e*μ i)
 let T (i:ι):=Image (pin i) (m-e*μ i) ⧸ shadowC H (pin i) (msg i)
  (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (B i) (m-e*μ i)
 let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
 let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
 have ht:=simultaneous (V:=stock k a w z q₀ L₀ d n)
  (W:=reserveC pin msg (fun i=>m-e*μ i) H a w z q₀ L₀ d n) (P:=T) f (by
   intro F hF hh
   refine in_reserveC.mpr ⟨hF,fun i=> ?_⟩
   obtain⟨G,_,hg⟩:=modTest_zeroC.mp (hh i)
   exact⟨G,hg⟩)
 rw[stock_dim] at ht
 refine ht.trans (Nat.add_le_add_right ?_ _)
 rw[←hc,←card_univ,←smul_eq_mul,←sum_const]
 exact sum_le_sum fun i _=>hB i
end
end Aster71.Bevel
end
end
end BevelReserve
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section BevelPile
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def count(a w z q₀ L₀:ℕ):=(tiles a w z q₀ L₀).card
def shelf(k:Type)[Field k](l a w z q₀ L₀:ℕ):=Banner.palette l (frame k a w z q₀ L₀)
def stack(k:Type)[Field k](l a w z q₀ L₀ h:ℕ):=Banner.palette l (stock k a w z q₀ L₀ 0 h)
theorem in_shelf:P∈shelf k l a w z q₀ L₀↔P.natDegree≤l∧ ∀i,P.coeff i∈frame k a w z q₀ L₀:=
 mem_palette
theorem in_stack:P∈stack k l a w z q₀ L₀ h↔P.natDegree≤l∧ ∀i,P.coeff i∈stock k a w z q₀ L₀ 0 h:=
 mem_palette
theorem stack_le:stack k l a w z q₀ L₀ h≤ shelf k l a w z q₀ L₀:=palette_mono le_rfl stock_le
theorem stock_full:stock k a w z q₀ L₀ d n≤physical k a w w d n:=by
 intro F hf
 refine DoubleCut.relax (q₀:=q₀) (z:=z) (series_mem.mpr fun x hx=>⟨?_,(series_mem.mp hf x hx).2⟩)
 exact(mem_filter.mp (series_mem.mp hf x hx).1).1
theorem stack_full:stack k l a w z q₀ L₀ h≤ slab k l a w h:=palette_mono le_rfl stock_full
theorem shelf_full:shelf k l a w z q₀ L₀≤rack k l a w:=
 palette_mono le_rfl (fun _ hf=>(Clipped.caps.mp (DoubleCut.caps.mp (caps.mp hf).1).1).1)
instance finite_stack:Module.Finite k (stack k l a w z q₀ L₀ h):=
 Submodule.finiteDimensional_of_le stack_full
theorem stack_dim(k:Type)[Field k](l a w z q₀ L₀ h:ℕ):
  finrank k (stack k l a w z q₀ L₀ h)=(l+1)*(h*count a w z q₀ L₀):=by
 rw[stack,palette_dim,stock_dim,volume]
 simp[count,smul_eq_mul,mul_comm]
theorem cell_mono(ha:a≤b)(hs:L₀≤L₁):
  frame k a w z q₀ L₀≤frame k b w z q₀ L₁:=by
 intro F hF
 refine member.mpr fun x hx=> ?_
 have h:=member.mp hF x hx
 rw[tile] at h ⊢
 omega
theorem shelf_product(hF:F∈frame k b u r r₀ L₁)(hP:P∈shelf k l a w z q₀ L₀):
  LC F*P∈shelf k l (b+a) (u+w) (r+z) (r₀+q₀) (L₁+L₀):=by
 obtain⟨hd,h⟩:=in_shelf.mp hP
 refine in_shelf.mpr ⟨(Polynomial.natDegree_C_mul_le ..).trans hd,fun i=> ?_⟩
 rw[Polynomial.coeff_C_mul]
 exact product hF (h i)
theorem shelf_const(D:Polynomial k)(hP:P∈shelf k l a w z q₀ L₀):
  LC (cc D)*P∈shelf k l a w z q₀ L₀:=by
 have hc:cc D∈frame k 0 0 0 0 0:=caps.mpr ⟨DoubleCut.caps.mpr ⟨const_box D,WeightCap.const _⟩,WeightCap.const _⟩
 simpa only[zero_add] using shelf_product hc hP
theorem thin(hh:0<h):
  F∈stock k a w z q₀ L₀ 0 h↔F∈frame k a w z q₀ L₀∧ ∀x,(F.coeff x).natDegree<h:=by
 constructor
 · intro hF
   refine⟨stock_le hF,fun x=> ?_⟩
   by_cases hx:x∈F.support
   · simpa only[zero_mul,add_zero] using (stock_mem.mp hF _ hx).2
   rw[MvPolynomial.notMem_support_iff.mp hx,Polynomial.natDegree_zero]
   exact hh
 rintro ⟨hF,hg⟩
 exact stock_mem.mpr fun x hx=>⟨member.mp hF x hx,by simpa using hg x⟩
theorem paint(f:Polynomial k→ Polynomial k)(hf:f 0=0)
  (hF:F∈frame k a w z q₀ L₀):repaint f F∈frame k a w z q₀ L₀:=by
 refine member.mpr fun x hx=>member.mp hF x ?_
 by_contra he
 exact mem_support_iff.mp hx (by rw[repaint_coeff f hf,notMem_support_iff.mp he,hf])
theorem divide_cell(hD:0<D.natDegree)(hF:F∈frame k a w z q₀ L₀):
  ∃G∈stock k a w z q₀ L₀ 0 D.natDegree,∃R∈frame k a w z q₀ L₀,F=G+cc D*R:=by
 have hd:(0:Polynomial k)%D=0:=by simp
 have hq:(0:Polynomial k)/D=0:=by simp
 refine⟨repaint (· % D) F,(thin hD).mpr ⟨paint _ hd hF,fun x=> ?_⟩,
  repaint (· / D) F,paint _ hq hF,?_⟩
 · rw[repaint_coeff _ hd]
   exact Polynomial.natDegree_mod_lt _ hD.ne'
 ext x:1
 rw[AddMonoidAlgebra.coeff_add,Finsupp.add_apply,MvPolynomial.coeff_C_mul,repaint_coeff _ hd,repaint_coeff _ hq]
 exact(EuclideanDomain.mod_add_div _ _).symm
theorem divide_shelf(hD:0<D.natDegree)(hP:P∈shelf k l a w z q₀ L₀):
  ∃Q∈stack k l a w z q₀ L₀ D.natDegree,∃S∈shelf k l a w z q₀ L₀,P=Q+LC (cc D)*S:=by
 obtain⟨hd,h⟩:=in_shelf.mp hP
 have hp (i:Fin (l+1)):=divide_cell hD (h i.val)
 choose G hG R hR he using hp
 let v (i:Fin (l+1)):stock k a w z q₀ L₀ 0 D.natDegree:=⟨G i,hG i⟩
 let rows₀ (i:Fin (l+1)):frame k a w z q₀ L₀:=⟨R i,hR i⟩
 refine⟨collect l _ v,⟨v,rfl⟩,collect l _ rows₀,⟨rows₀,rfl⟩,?_⟩
 apply Polynomial.ext
 intro i
 rw[Polynomial.coeff_add,Polynomial.coeff_C_mul]
 rcases lt_or_ge i (l+1) with hi|hi
 · rw[collect_low v hi,collect_low rows₀ hi]
   exact he ⟨i,hi⟩
 rw[collect_high v hi,collect_high rows₀ hi,mul_zero,add_zero]
 exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
end Aster71.Bevel
end
end
end BevelPile
section BevelTangent
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
theorem first_var:xx 0∈frame k 1 0 0 0 1:=by
 refine member.mpr fun x hx=> ?_
 rw[MvPolynomial.support_X,mem_singleton] at hx
 subst x
 rw[tile,ord_eq,deg_eq]
 simp[Finsupp.single_apply]
theorem raise_cell(hh:0<h)(hF:F∈stock k a w z q₀ L₀ 0 h):
  xx 0*F∈stock k (a+1) w z q₀ (L₀+1) 0 h:=by
 obtain⟨hb,hf⟩:=(thin hh).mp hF
 refine(thin hh).mpr ⟨?_,?_⟩
 · simpa only[zero_add,add_comm 1] using product first_var hb
 rw[mul_comm]
 exact Light.mul_var hh hf _
theorem drop_cell(hh:0<h)(hF:xx 0*F∈stock k a w z q₀ L₀ 0 h):
  F∈stock k (a-1) w z q₀ (L₀-1) 0 h∧(a=0→F=0):=by
 have ht:=Banner.drop_column hh (stock_full hF)
 refine⟨stock_mem.mpr fun x hx=> ?_,ht.2⟩
 have hz:Finsupp.single (0:Coord) 1+x∈(xx 0*F).support:=by
  rw[MvPolynomial.mem_support_iff,MvPolynomial.coeff_X_mul]
  exact MvPolynomial.mem_support_iff.mp hx
 have he:=(stock_mem.mp hF _ hz).1
 rw[tile,deg_eq] at he
 have hx':=(phys_mem.mp ht.1 x hx)
 have hy:=entry.mp hx'.1
 simp only[Finsupp.add_apply,Finsupp.single_apply] at he
 norm_num at he
 exact⟨tile.mpr ⟨hy.1,hy.2.1,by omega,by omega,by rw[deg_eq];omega⟩,hx'.2⟩
theorem stock_mono(ha:a≤b)(hs:L₀≤L₁):stock k a w z q₀ L₀ 0 h≤ stock k b w z q₀ L₁ 0 h:=by
 intro F hF
 refine stock_mem.mpr fun x hx=>⟨?_,(stock_mem.mp hF x hx).2⟩
 exact member.mp (cell_mono ha hs (stock_le hF)) x hx
theorem raise_one(hh:0<h)(hP:P∈stack k l a w z q₀ L₀ h):
  tangent k*P∈stack k (l+1) (a+1) w z q₀ (L₀+1) h:=by
 obtain⟨hd,hc⟩:=in_stack.mp hP
 refine in_stack.mpr ⟨Polynomial.natDegree_mul_le.trans ?_,fun i=> ?_⟩
 · rw[tangent_degree]
   omega
 rw[tangent_coeff]
 refine Submodule.sub_mem _ ?_ (raise_cell hh (hc i))
 cases i with
 | zero=>rw[Polynomial.coeff_X_mul_zero];exact Submodule.zero_mem _
 | succ i=>rw[Polynomial.coeff_X_mul];exact stock_mono (Nat.le_succ _) (Nat.le_succ _) (hc i)
theorem drop_coeff(hh:0<h)(hP:tangent k*P∈stack k l a w z q₀ L₀ h)(i:ℕ):
  P.coeff i∈stock k (a-1) w z q₀ (L₀-1) 0 h∧(a=0→ P.coeff i=0):=by
 induction i with
 | zero=>
  apply drop_cell hh
  have he:=(in_stack.mp hP).2 0
  rw[tangent_coeff,Polynomial.coeff_X_mul_zero,zero_sub] at he
  exact(Submodule.neg_mem_iff _).mp he
 | succ i ih=>
  apply drop_cell hh
  have he:=(in_stack.mp hP).2 (i+1)
  rw[tangent_coeff,Polynomial.coeff_X_mul] at he
  exact(Submodule.sub_mem_iff_right _ (stock_mono (Nat.sub_le _ _) (Nat.sub_le _ _) ih.1)).mp he
theorem drop_one(hh:0<h)(hP:tangent k*P∈stack k l a w z q₀ L₀ h):
  P∈stack k (l-1) (a-1) w z q₀ (L₀-1) h∧(a=0→ P=0):=by
 refine⟨in_stack.mpr ⟨?_,fun i=>(drop_coeff hh hP i).1⟩,fun ha=> ?_⟩
 · by_cases he:P=0
   · rw[he,Polynomial.natDegree_zero];omega
   have hd:=(in_stack.mp hP).1
   rw[Polynomial.natDegree_mul (tangent_ne _) he,tangent_degree] at hd
   omega
 apply Polynomial.ext
 intro i
 rw[Polynomial.coeff_zero]
 exact(drop_coeff hh hP i).2 ha
theorem raise_many(hh:0<h)(hP:P∈stack k l a w z q₀ L₀ h)(b:ℕ):
  tangent k^b*P∈stack k (l+b) (a+b) w z q₀ (L₀+b) h:=by
 induction b with
 | zero=>simpa only[pow_zero,one_mul,add_zero] using hP
 | succ b ih=>
  rw[pow_succ',mul_assoc]
  exact raise_one hh ih
theorem drop_many(hh:0<h)(hP:tangent k^b*P∈stack k l a w z q₀ L₀ h):
  P∈stack k (l-b) (a-b) w z q₀ (L₀-b) h∧(a<b→ P=0):=by
 induction b generalizing l a L₀ with
 | zero=>
  rw[pow_zero,one_mul] at hP
  exact⟨hP,by omega⟩
 | succ b ih=>
  rw[pow_succ',mul_assoc] at hP
  obtain⟨hq,he⟩:=drop_one hh hP
  obtain⟨hs,hz⟩:=ih hq
  simp only[Nat.sub_sub,add_comm 1] at hs
  refine⟨hs,fun ha=> ?_⟩
  by_cases h₀:a=0
  · exact(mul_eq_zero.mp (he h₀)).resolve_left (pow_ne_zero _ (tangent_ne k))
  exact hz (by omega)
def remainderCell(k:Type)[Field k](l a w z q₀ L₀ h b:ℕ):=
 if b≤a then stack k (l-b) (a-b) w z q₀ (L₀-b) h else ⊥
theorem remainder_eq(hD:0<D.natDegree)(hl:b≤l)(hs:a≤L₀)(w z q₀:ℕ):
  stack k l a w z q₀ L₀ D.natDegree⊓atPole D b =
   (remainderCell k l a w z q₀ L₀ D.natDegree b).map (LinearMap.mulLeft k (tangent k^b)):=by
 apply le_antisymm
 · intro P hP
   obtain⟨hp,he⟩:=Submodule.mem_inf.mp hP
   obtain⟨Q,rfl⟩:=(residue_pole hD (stack_full hp)).mp he
   refine⟨Q,?_,rfl⟩
   obtain⟨hq,hz⟩:=drop_many hD hp
   rw[remainderCell]
   split
   · exact hq
   change Q=0
   exact hz (by omega)
 rintro _ ⟨P,hP,rfl⟩
 change tangent k^b*P∈_
 refine Submodule.mem_inf.mpr ⟨?_,tangent_mem D b P⟩
 rw[remainderCell] at hP
 split at hP
 · rename_i ha
   have hh:=raise_many hD hP b
   rwa[Nat.sub_add_cancel hl,Nat.sub_add_cancel ha,Nat.sub_add_cancel (ha.trans hs)] at hh
 change P=0 at hP
 rw[hP,mul_zero]
 exact Submodule.zero_mem _
end Aster71.Bevel
end
end
end BevelTangent
section BevelDepth
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def poleImg(D:Polynomial k)(l a w z q₀ L₀ b:ℕ):=
 (shelf k l a w z q₀ L₀).map (testPole D b)
def topImg(D:Polynomial k)(l a w z q₀ L₀ b:ℕ):=
 (stack k l a w z q₀ L₀ D.natDegree).map (testPole D b)
def endImg(D:Polynomial k)(l a w z q₀ L₀ b:ℕ):=
 (shelf k l a w z q₀ L₀).map (liftPole D b)
theorem decompose(hD:0<D.natDegree)(l a w z q₀ L₀ b:ℕ):
  poleImg D l a w z q₀ L₀ b=topImg D l a w z q₀ L₀ b⊔endImg D l a w z q₀ L₀ b:=by
 apply le_antisymm
 · rintro _ ⟨P,hP,rfl⟩
   obtain⟨Q,hQ,S,hS,rfl⟩:=divide_shelf hD hP
   rw[map_add]
   exact Submodule.add_mem_sup ⟨Q,hQ,rfl⟩ ⟨S,hS,rfl⟩
 refine sup_le (Submodule.map_mono stack_le) ?_
 rintro _ ⟨P,hP,rfl⟩
 exact⟨_,shelf_const D hP,rfl⟩
theorem disjoint(hD:0<D.natDegree)(l a w z q₀ L₀ b:ℕ):
  Disjoint (topImg D l a w z q₀ L₀ b) (endImg D l a w z q₀ L₀ b):=by
 rw[Submodule.disjoint_def]
 rintro _ ⟨P,hP,rfl⟩ ⟨Q,_,he⟩
 rw[lift_apply] at he
 rw[pole_eq_zero]
 apply pole_separate (Q:=Q) hD (stack_full hP)
 rw[←pole_eq_zero,map_sub,he,sub_self]
instance top_finite:Module.Finite k (topImg D l a w z q₀ L₀ b):=by
 unfold topImg
 infer_instance
def deficit(l a w z q₀ L₀ b:ℕ):=
 if b≤a then (l-b+1)*count (a-b) w z q₀ (L₀-b) else 0
theorem end_finite(hn:D≠0)(ih:Module.Finite k (poleImg D l a w z q₀ L₀ b)):
  Module.Finite k (endImg D l a w z q₀ L₀ (b+1)):=by
 have hs:= @shift_finite k _ (Labels k) _ _ (shelf k l a w z q₀ L₀) (atPole D (b+1)) (atPole D b)
 have hh:=hs (LinearMap.mulLeft k (LC (cc D)))
 have hp:=hh (fun x=>pole_shift (b:=b) (P:=x) hn)
 have ht:=hp ih
 exact ht
theorem end_rank(hn:D≠0)(l a w z q₀ L₀ b:ℕ):
  finrank k (endImg D l a w z q₀ L₀ (b+1))=finrank k (poleImg D l a w z q₀ L₀ b):=by
 have hs:= @shift_rank k _ (Labels k) _ _ (shelf k l a w z q₀ L₀) (atPole D (b+1)) (atPole D b)
 have hh:=hs (LinearMap.mulLeft k (LC (cc D)))
 have hp:=hh (fun x=>pole_shift (b:=b) (P:=x) hn)
 exact hp
theorem base_rank(D:Polynomial k)(l a w z q₀ L₀:ℕ):poleImg D l a w z q₀ L₀ 0=⊥ := by
 apply eq_bot_iff.mpr
 rintro _ ⟨P,hP,rfl⟩
 rw[Submodule.mem_bot,pole_eq_zero,pole_zero]
 exact Submodule.mem_top
theorem all_finite(hD:0<D.natDegree)(l a w z q₀ L₀ b:ℕ):
  Module.Finite k (poleImg D l a w z q₀ L₀ b):=by
 induction b with
 | zero=>rw[base_rank];infer_instance
 | succ b ih=>
  have hn:D≠0:=Polynomial.ne_zero_of_natDegree_gt hD
  have ht:Module.Finite k (endImg D l a w z q₀ L₀ (b+1)):=
   end_finite hn ih
  rw[decompose hD]
  exact finite_sup (topImg D l a w z q₀ L₀ (b+1)) (endImg D l a w z q₀ L₀ (b+1)) top_finite ht
theorem rank_step(hD:0<D.natDegree)(l a w z q₀ L₀ b:ℕ):
  finrank k (poleImg D l a w z q₀ L₀ (b+1))=
   finrank k (topImg D l a w z q₀ L₀ (b+1))+finrank k (poleImg D l a w z q₀ L₀ b):=by
 have hn:=Polynomial.ne_zero_of_natDegree_gt hD
 have hi:=all_finite hD l a w z q₀ L₀ b
 have ht:Module.Finite k (endImg D l a w z q₀ L₀ (b+1)):=
  end_finite hn hi
 rw[decompose hD]
 have he:= @add_dim k _ _ _ _ (topImg D l a w z q₀ L₀ (b+1)) (endImg D l a w z q₀ L₀ (b+1))
  top_finite ht (disjoint hD l a w z q₀ L₀ (b+1))
 rw[he]
 exact congrArg (finrank k (topImg D l a w z q₀ L₀ (b+1)) + ·) (end_rank hn l a w z q₀ L₀ b)
theorem top_rank(hD:0<D.natDegree)(hl:b≤l)(hs:a≤L₀)(w z q₀:ℕ):
  finrank k (topImg D l a w z q₀ L₀ b)+D.natDegree*deficit l a w z q₀ L₀ b =
   D.natDegree*((l+1)*count a w z q₀ L₀):=by
 have hr:=image_kernel (M:=Labels k) (stack k l a w z q₀ L₀ D.natDegree) (atPole D b)
 have hh:Function.Injective (LinearMap.mulLeft k (tangent k^b)):=
  fun _ _ h=>mul_left_cancel₀ (pow_ne_zero _ (tangent_ne k)) h
 rw[remainder_eq hD hl hs,inj_map_dim (k:=k) (M:=Labels k) (N:=Labels k) (remainderCell k l a w z q₀ L₀ D.natDegree b) (f:=LinearMap.mulLeft k (tangent k^b)) hh,stack_dim] at hr
 change finrank k (topImg D l a w z q₀ L₀ b)+finrank k (remainderCell k l a w z q₀ L₀ D.natDegree b)=_ at hr
 rw[mul_left_comm D.natDegree,←hr]
 apply congrArg (Nat.add _)
 rw[deficit,remainderCell]
 by_cases hh:b≤a
 · rw[ite_eq_left hh,ite_eq_left hh,stack_dim];ring
 rw[ite_eq_right hh,ite_eq_right hh,mul_zero,finrank_bot]
theorem rank_depth(hD:0<D.natDegree)(hb:b≤l)(hs:a≤L₀)(w z q₀:ℕ):
  finrank k (poleImg D l a w z q₀ L₀ b)+D.natDegree*(∑j∈range b,deficit l a w z q₀ L₀ (j+1))=
   D.natDegree*(b*((l+1)*count a w z q₀ L₀)):=by
 induction b with
 | zero=>rw[base_rank,finrank_bot,sum_range_zero,zero_mul,mul_zero,zero_add]
 | succ b ih=>
  rw[rank_step hD,sum_range_succ,mul_add,add_comm (D.natDegree*_),add_add_add_comm,
   top_rank hD hb hs,ih (by omega)]
  ring
end Aster71.Bevel
end
end
end BevelDepth
section BevelExact
set_option linter.unusedSectionVars false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{L₀ L₁ t₀:ℕ}
open Banner
variable{P S U:Labels k}{D:Polynomial k}{ι:Type}
 {pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
def degree(a w z p L₀:ℕ):= ∑x∈tiles a w z p L₀,x.degree
def depth(a w z p L₀:ℕ):= ∑x∈tiles a w z p L₀,(x 1+x 2+x 3)
def poles(a w z p L₀:ℕ):= ∑x∈tiles a w z p L₀,(x 0+1).choose 2
def raise0(v:ℕ)(x:Shape):Shape:=vec (x 0+v) (x 1) (x 2) (x 3)
def drop0(v:ℕ)(x:Shape):Shape:=vec (x 0-v) (x 1) (x 2) (x 3)
theorem grow(v:ℕ)(x:Shape):drop0 v (raise0 v x)=x:=by
 ext i;fin_cases i
 · exact Nat.add_sub_cancel _ _
 all_goals rfl
theorem shrink(h:v≤x 0):raise0 v (drop0 v x)=x:=by
 ext i;fin_cases i
 · exact Nat.sub_add_cancel h
 all_goals rfl
theorem add_cap(x:Shape)(v a w z p L₀:ℕ):
  raise0 v x∈tiles (a+v) w z p (L₀+v)↔x∈tiles a w z p L₀:=by
 rw[tile,tile,ord_eq,deg_eq,ord_eq x,deg_eq x]
 change (x 0+v+x 1+x 2+x 3≤a+v∧x 1+2*x 2+3*x 3≤w∧x 3≤z∧x 2+x 3≤p ∧
  x 0+v+x 1+x 2+x 3+(x 1+x 2+x 3)≤L₀+v)↔_
 omega
theorem deficit_sum(hj:j<l)(hs:a≤L₀)(w z p:ℕ):
  deficit l a w z p L₀ (j+1)= ∑x∈tiles a w z p L₀,if j<x 0 then (l-j) else 0:=by
 rw[←sum_filter,sum_const,smul_eq_mul,mul_comm,deficit]
 split
 · rename_i he
   rw[show l-(j+1)+1=l-j by omega,count]
   apply congrArg ((l-j)*·)
   refine card_nbij' (raise0 (j+1)) (drop0 (j+1)) ?_ ?_ ?_ ?_
   · intro x hx
     have h:=(add_cap x (j+1) _ _ _ _ _).mpr hx
     rw[Nat.sub_add_cancel he,Nat.sub_add_cancel (he.trans hs)] at h
     exact mem_filter.mpr ⟨h,show j<x 0+(j+1) by omega⟩
   · intro x hx
     obtain⟨h,hx'⟩:=mem_filter.mp hx
     change drop0 (j+1) x∈tiles (a-(j+1)) w z p (L₀-(j+1))
     rw[←add_cap _ (j+1),shrink (by omega:j+1≤x 0),Nat.sub_add_cancel he,Nat.sub_add_cancel (he.trans hs)]
     exact h
   · exact fun x _=>grow _ _
   · exact fun _ hx=>shrink (mem_filter.mp hx).2
 · rename_i he
   have hg:(tiles a w z p L₀).filter (fun x=>j<x 0)=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain⟨hx,hy⟩:=mem_filter.mp hx
    have hz:=(tile.mp hx).1
    rw[deg_eq] at hz;omega
   rw[hg,card_empty,mul_zero]
theorem penalty_sum(hv:v≤l):
  (∑j∈range v,(l-j))+(v+1).choose 2=(l+1)*v:=by
 induction v with
 | zero=>simp
 | succ v ih=>
  specialize ih (by omega)
  rw[sum_range_succ,Nat.choose_succ_succ' (v+1) 1,Nat.choose_one_right,Nat.mul_succ,show 1+1=(2:ℕ) by rfl]
  omega
theorem total_loss(ha:a≤b)(hb:b≤l)(hs:a≤L₀)(w z p:ℕ):
  (∑j∈range b,deficit l a w z p L₀ (j+1))+poles a w z p L₀+(l+1)*depth a w z p L₀ =
  (l+1)*degree a w z p L₀:=by
 have hh:(∑j∈range b,deficit l a w z p L₀ (j+1)) =
   ∑x∈tiles a w z p L₀,∑j∈range b,if j<x 0 then l-j else 0:=by
  rw[sum_comm (s:=tiles a w z p L₀)]
  exact sum_congr rfl fun j hj=>deficit_sum ((mem_range.mp hj).trans_le hb) hs w z p
 rw[hh,poles,depth,degree,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
 refine sum_congr rfl fun x hx=> ?_
 have hd:=(tile.mp hx).1
 rw[deg_eq] at hd
 have hf:(range b).filter (fun j=>j<x 0)=range (x 0):=by
  ext j
  rw[mem_filter,mem_range,mem_range];omega
 rw[←sum_filter,hf,penalty_sum (by omega),deg_eq,←Nat.mul_add]
 ring
theorem exact_rank(hD:0<D.natDegree)(ha:a≤b)(hb:b≤l)(hs:a≤L₀)(w z p:ℕ):
  finrank k (poleImg D l a w z p L₀ b)+D.natDegree*((l+1)*degree a w z p L₀)=
  D.natDegree*((l+1)*(b*count a w z p L₀+depth a w z p L₀)+poles a w z p L₀):=by
 rw[←total_loss ha hb hs,mul_add,mul_add,←add_assoc,←add_assoc,rank_depth hD hb hs]
 ring
end Aster71.Bevel
end
end
end BevelExact
end
