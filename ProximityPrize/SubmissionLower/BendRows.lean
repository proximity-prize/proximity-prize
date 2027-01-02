import ProximityPrize.SubmissionLower.Arc022
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 120000
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
section
/- AsterBannerPull71 -/
section
/-! After a label derivative of order i, the common pole still counts with exponent a minus i. -/
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv
local notation "Coord" => Fin 4
variable{F G H R:ahI k}{P Q S:ahJ k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
namespace ajz
variable{A:ajz k}{z:k}{g₀:Polynomial k}
def residue(A:ajz k)(D:Polynomial k)(z:k)(g₀:Polynomial k):=
 D∣(Polynomial.C A.anchor-Polynomial.C z)*A.unit-g₀*A.aH9 z
variable{T:Type} [CommRing T]{φ:ahI k →+* T}
theorem aJq(hr:A.residue D z g₀)
  (ht:φ (cc D)∣φ (xx 0)-φ (cc g₀)):
  φ (cc D)∣(aIf z φ A.aIa).coeff 0:=by
 have hx:=map_dvd φ (map_dvd cc hr)
 rw[map_sub,map_sub,map_mul cc g₀,map_mul φ (cc g₀)] at hx
 have hy:=dvd_mul_of_dvd_left ht (φ (cc (A.aH9 z)))
 rw[sub_mul] at hy
 rw[aIP,A.aIh,map_sub,map_mul φ (xx 0)]
 have hh:=dvd_sub hx hy
 rwa[sub_sub_sub_cancel_right] at hh
theorem pull(hr:A.residue D z g₀)
  (ht:φ (cc D)∣φ (xx 0)-φ (cc g₀))
  (hp:P∈ahS k l a w)(hq:Q.natDegree≤l)
  (hc:A.swap l P-LC H*Q∈aHD D a)(i:ℕ):
  ∃G,φ (cc D)^(a-i)∣φ (cc (A.determinant^l)*aHC z i P-H*G):=by
 have he:=A.lift (aIQ z φ (cc D)) hp hq hc (aJq hr ht) i
 rw[aIP,map_sub (aHC z i),←map_pow LC,aIj,aIj,←map_pow cc] at he
 exact⟨_,he⟩
end ajz
end aaa.aab
end
end
/- AsterBannerLight71 -/
section
/-! Translation by the zeroth jet preserves the scalar residue space. -/
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv
local notation "Coord" => Fin 4
variable{F G H R:ahI k}{P Q S:ahJ k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
def Light(h:ℕ)(F:ahI k):= ∀x,(F.coeff x).natDegree<h
theorem Light.zero(hh:0<h):Light h (0:ahI k):=by
 intro x
 simp[hh]
theorem Light.add(hF:Light h F)(hG:Light h G):Light h (F+G):=by
 intro x
 rw[AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
 exact lt_of_le_of_lt (Polynomial.natDegree_add_le ..) (max_lt (hF _) (hG _))
theorem Light.sum{ι:Type}(hh:0<h)(T:Finset ι)(f:ι→ahI k)
  (hf:∀i∈T,Light h (f i)):Light h (∑i∈T,f i):=by
 induction T using Finset.induction_on with
 | empty=>rw[sum_empty];exact zero hh
 | @insert a T ha ih=>
  rw[sum_insert ha]
  exact(hf a (mem_insert_self ..)).add (ih (fun i hi=>hf i (mem_insert_of_mem hi)))
theorem Light.nat_mul(hh:0<h)(hF:Light h F)(n:ℕ):Light h ((n:ahI k)*F):=by
 induction n with
 | zero=>rw[Nat.cast_zero,zero_mul];exact zero hh
 | succ n ih=>rw[Nat.cast_succ,add_mul,one_mul];exact ih.add hF
theorem Light.aJz(hh:0<h)(hF:Light h F)(i:Coord):Light h (F*xx i):=by
 intro x
 rw[MvPolynomial.coeff_mul_X']
 split
 · exact hF _
 rw[Polynomial.natDegree_zero]
 exact hh
theorem Light.mul_pow(hh:0<h)(hF:Light h F)(n:ℕ):Light h (F*xx 0^n):=by
 induction n with
 | zero=>rw[pow_zero,mul_one];exact hF
 | succ n ih=>rw[pow_succ,←mul_assoc];exact ih.aJz hh _
theorem aJ9(hh:0<h)(hP:P∈aBV k l a w h)(i:ℕ):Light h (P.coeff i):=
 ((aHj hh).mp ((aF9.mp hP).2 i)).2
theorem aKj(hh:0<h)(hP:P∈aBV k l a w h)(i:ℕ):
  Light h ((Polynomial.taylor (xx 0) P).coeff i):=by
 rw[Polynomial.taylor_coeff,Polynomial.eval_eq_sum,Polynomial.sum_def]
 apply Light.sum hh
 intro j _
 rw[Polynomial.hasseDeriv_coeff]
 exact((aJ9 hh hP _).nat_mul hh _).mul_pow hh _
end aaa.aab
end
end
/- AsterBannerResidue71 -/
section
/-! In one residue layer, a contact is precisely divisibility by the translated label. -/
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv
local notation "Coord" => Fin 4
variable{F G H R:ahI k}{P Q S:ahJ k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
theorem Light.cancel(hF:Light D.natDegree F)(h:cc D∣F):F=0:=by
 obtain⟨G,rfl⟩:=h
 by_contra he
 obtain⟨x,hx⟩:=MvPolynomial.support_nonempty.mpr he
 have hm:(cc D*G).coeff x≠0:=MvPolynomial.mem_support_iff.mp hx
 have hd:=hF x
 rw[MvPolynomial.coeff_C_mul] at hm hd
 exact(Polynomial.natDegree_le_of_dvd (dvd_mul_right _ _) hm).not_gt hd
theorem aJ2(hD:0<D.natDegree)(hP:P∈aBV k l a w D.natDegree)
  (he:P-LC (cc D)*Q∈aHD D b):tangent k^b∣P:=by
 have hz:LV^b∣Polynomial.taylor (xx 0) P:=by
  refine Polynomial.X_pow_dvd_iff.mpr fun i hi=> ?_
  have hh:=(dvd_pow_self (cc D) (show b-i≠0 by omega)).trans (he i hi)
  rw[map_sub,Polynomial.coeff_sub,Polynomial.taylor_mul,Polynomial.taylor_C,
   Polynomial.coeff_C_mul] at hh
  exact(aKj hD hP i).cancel ((dvd_sub_left (dvd_mul_right _ _)).mp hh)
 obtain⟨S,hs⟩:=hz
 refine⟨Polynomial.taylor (-(xx 0)) S,?_⟩
 apply Polynomial.taylor_injective (xx 0)
 rw[tangent,Polynomial.taylor_mul,Polynomial.taylor_pow,Polynomial.taylor_X_sub_C,
  Polynomial.taylor_taylor,add_neg_cancel,Polynomial.taylor_zero,hs]
theorem aJ4(hD:0<D.natDegree)(hP:P∈aBV k l a w D.natDegree):
  P∈aHD D b↔tangent k^b∣P:=by
 constructor
 · intro h
   apply aJ2 (Q:=(0:ahJ k)) hD hP
   have hh:P-LC (cc D)*(0:ahJ k)=P:=by simp
   rw[hh]
   exact h
 rintro ⟨Q,rfl⟩
 exact aJb D b Q
theorem aJV(hD:0<D.natDegree)(hP:P∈aBV k l a w D.natDegree)
  (he:P-LC (cc D)*Q∈aHD D b):P∈aHD D b:=
 (aJ4 hD hP).mpr (aJ2 hD hP he)
end aaa.aab
end
end
/- AsterBannerColumn71 -/
section
/-! The zeroth jet raises exactly the total cap and preserves the other two bounds. -/
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv
local notation "Coord" => Fin 4
variable{F G H R:ahI k}{P Q S:ahJ k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
theorem aJh:xx 0∈box k 1 0 0:=by
 refine mem_box.mpr fun x hx=> ?_
 rw[MvPolynomial.support_X,mem_singleton] at hx
 subst x
 rw[entry,ad8,adW]
 simp[Finsupp.single_apply]
theorem aJY(hh:0<h)(hF:F∈awu k a w w 0 h):
  xx 0*F∈awu k (a+1) w w 0 h:=by
 obtain⟨hb,hf⟩:=(aHj hh).mp hF
 refine(aHj hh).mpr ⟨?_,?_⟩
 · simpa only[zero_add,add_comm 1] using aGs aJh hb
 rw[mul_comm]
 exact Light.aJz hh hf _
theorem aJm(hh:0<h)(hF:xx 0*F∈awu k a w w 0 h):
  F∈awu k (a-1) w w 0 h∧(a=0→F=0):=by
 by_cases he:F=0
 · exact⟨by rw[he];exact Submodule.zero_mem _,fun _=>he⟩
 obtain⟨hb,hf⟩:=(aHj hh).mp hF
 have hx:xx 0≠0:=MvPolynomial.X_ne_zero _
 rw[aF7,MvPolynomial.totalDegree_mul_of_isDomain hx he,MvPolynomial.totalDegree_X,
  Raw.aGc hx he] at hb
 refine⟨(aHj hh).mpr ⟨aF7.mpr ⟨by omega,by omega⟩,fun x=> ?_⟩,by omega⟩
 rw[←MvPolynomial.coeff_X_mul x 0 F]
 exact hf _
theorem aJi(ha:a≤b):awu k a w w 0 h≤awu k b w w 0 h:=by
 intro F hF
 refine aGx.mpr fun x hx=>⟨?_,(aGx.mp hF x hx).2⟩
 exact mem_box.mp (aFB ha le_rfl le_rfl (aGw hF)) x hx
end aaa.aab
end
end
/- AsterBannerTangent71 -/
section
/-! Multiplication by the translated label consumes one unit of each ordinary degree. -/
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv
local notation "Coord" => Fin 4
variable{F G H R:ahI k}{P Q S:ahJ k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
theorem aKi(k:Type)[Field k]:tangent k≠0:=Polynomial.X_sub_C_ne_zero _
theorem aKh(k:Type)[Field k]:(tangent k).natDegree=1:=
 Polynomial.natDegree_X_sub_C _
theorem aKg(Q:ahJ k)(i:ℕ):
  (tangent k*Q).coeff i=(LV*Q).coeff i-xx 0*Q.coeff i:=by
 have he:tangent k*Q=LV*Q-LC (xx 0)*Q:=_root_.sub_mul LV (LC (xx 0)) Q
 rw[he,Polynomial.coeff_sub,Polynomial.coeff_C_mul]
theorem aJ0(hh:0<h)(hP:P∈aBV k l a w h):
  tangent k*P∈aBV k (l+1) (a+1) w h:=by
 obtain⟨hd,hc⟩:=aF9.mp hP
 refine aF9.mpr ⟨Polynomial.natDegree_mul_le.trans ?_,fun i=> ?_⟩
 · rw[aKh]
   omega
 rw[aKg]
 refine Submodule.sub_mem _ ?_ (aJY hh (hc i))
 cases i with
 | zero=>rw[Polynomial.coeff_X_mul_zero];exact Submodule.zero_mem _
 | succ i=>rw[Polynomial.coeff_X_mul];exact aJi (by omega) (hc i)
theorem aJo(hh:0<h)(hP:tangent k*P∈aBV k l a w h)(i:ℕ):
  P.coeff i∈awu k (a-1) w w 0 h∧(a=0→ P.coeff i=0):=by
 induction i with
 | zero=>
  apply aJm hh
  have he:=(aF9.mp hP).2 0
  rw[aKg,Polynomial.coeff_X_mul_zero,zero_sub] at he
  exact(Submodule.neg_mem_iff _).mp he
 | succ i ih=>
  apply aJm hh
  have he:=(aF9.mp hP).2 (i+1)
  rw[aKg,Polynomial.coeff_X_mul] at he
  exact(Submodule.sub_mem_iff_right _ (aJi (Nat.sub_le _ _) ih.1)).mp he
theorem aJp(hh:0<h)(hP:tangent k*P∈aBV k l a w h):
  P∈aBV k (l-1) (a-1) w h∧(a=0→ P=0):=by
 refine⟨aF9.mpr ⟨?_,fun i=>(aJo hh hP i).1⟩,fun ha=> ?_⟩
 · by_cases he:P=0
   · rw[he,Polynomial.natDegree_zero];omega
   have hd:=(aF9.mp hP).1
   rw[Polynomial.natDegree_mul (aKi _) he,aKh] at hd
   omega
 apply Polynomial.ext
 intro i
 rw[Polynomial.coeff_zero]
 exact(aJo hh hP i).2 ha
end aaa.aab
end
end
/- AsterBannerKernel71 -/
section
/-! An exact description of the kernel in one residue layer. -/
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv
local notation "Coord" => Fin 4
variable{F G H R:ahI k}{P Q S:ahJ k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
theorem aJZ(hh:0<h)(hP:P∈aBV k l a w h)(b:ℕ):
  tangent k^b*P∈aBV k (l+b) (a+b) w h:=by
 induction b with
 | zero=>simpa only[pow_zero,one_mul,add_zero] using hP
 | succ b ih=>
  rw[pow_succ',mul_assoc]
  exact aJ0 hh ih
theorem aJn(hh:0<h)(hP:tangent k^b*P∈aBV k l a w h):
  P∈aBV k (l-b) (a-b) w h∧(a<b→ P=0):=by
 induction b generalizing l a with
 | zero=>
  rw[pow_zero,one_mul] at hP
  exact⟨hP,by omega⟩
 | succ b ih=>
  rw[pow_succ',mul_assoc] at hP
  obtain⟨hq,he⟩:=aJp hh hP
  obtain⟨hs,hz⟩:=ih hq
  rw[Nat.sub_sub,Nat.sub_sub,add_comm 1] at hs
  refine⟨hs,fun ha=> ?_⟩
  by_cases h₀:a=0
  · exact(mul_eq_zero.mp (he h₀)).resolve_left (pow_ne_zero _ (aKi k))
  exact hz (by omega)
def aJ1(k:Type)[Field k](l a w h b:ℕ):=
 if b≤a then aBV k (l-b) (a-b) w h else ⊥
theorem aJ3(hD:0<D.natDegree)(hl:b≤l)(a w:ℕ):
  aBV k l a w D.natDegree⊓aHD D b =
   (aJ1 k l a w D.natDegree b).map (LinearMap.mulLeft k (tangent k^b)):=by
 apply le_antisymm
 · intro P hP
   obtain⟨hp,he⟩:=Submodule.mem_inf.mp hP
   obtain⟨Q,rfl⟩:=(aJ4 hD hp).mp he
   refine⟨Q,?_,rfl⟩
   obtain⟨hq,hz⟩:=aJn hD hp
   rw[aJ1]
   split
   · exact hq
   change Q=0
   exact hz (by omega)
 rintro _ ⟨P,hP,rfl⟩
 change tangent k^b*P∈_
 refine Submodule.mem_inf.mpr ⟨?_,aJb D b P⟩
 rw[aJ1] at hP
 split at hP
 · rename_i ha
   have hh:=aJZ hD hP b
   rwa[Nat.sub_add_cancel hl,Nat.sub_add_cancel ha] at hh
 change P=0 at hP
 rw[hP,mul_zero]
 exact Submodule.zero_mem _
end aaa.aab
end
end
/- AsterBannerLinear71 -/
section
/-! Linear identities for one low residue and the shifted quotient. -/
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable{M N L:Type} [AddCommGroup M][Module k M]
 [AddCommGroup N][Module k N][AddCommGroup L][Module k L]
theorem aJ6(V:Submodule k M)(f:M →ₗ[k] N)(g:M →ₗ[k] L)
  (h:∀x,f x=0↔g x=0)[Module.Finite k (V.map g)]:
  Module.Finite k (V.map f):=by
 have he:LinearMap.ker f=LinearMap.ker g:=by
  ext x
  rw[LinearMap.mem_ker,LinearMap.mem_ker]
  exact h x
 have hg:Module.Finite k (LinearMap.range (g.domRestrict V)):=by
  rw[LinearMap.range_domRestrict]
  infer_instance
 rw[←LinearMap.range_domRestrict]
 have hh:=Module.Finite.equiv (g.domRestrict V).quotKerEquivRange.symm
 have hg':Module.Finite k (V ⧸ LinearMap.ker (f.domRestrict V)):=by
  rw[LinearMap.ker_domRestrict,he,←LinearMap.ker_domRestrict]
  exact hh
 exact Module.Finite.equiv (f.domRestrict V).quotKerEquivRange
theorem aJt(V W:Submodule k M)[Module.Finite k V]:
  finrank k (V.map W.mkQ)+finrank k (V⊓W:Submodule k M)=finrank k V:=by
 have hg:=(W.mkQ.domRestrict V).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,LinearMap.ker_domRestrict,Submodule.ker_mkQ,
  ←Submodule.finrank_map_subtype_eq,Submodule.map_comap_eq,Submodule.range_subtype] at hg
 exact hg
theorem ahM(V:Submodule k M){f:M →ₗ[k] N}(hf:Function.Injective f):
  finrank k (V.map f)=finrank k V:=by
 rw[←LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj]
 exact fun _ _ he=>Subtype.ext (hf he)
theorem aJe(V W:Submodule k M)[Module.Finite k V][Module.Finite k W]
  (h:Disjoint V W):
  finrank k (V⊔W:Submodule k M)=finrank k V+finrank k W:=by
 have he:=Submodule.finrank_sup_add_finrank_inf_eq V W
 rw[disjoint_iff.mp h,finrank_bot,add_zero] at he
 exact he
end aaa.aab
end
end
/- AsterBannerImage71 -/
section
/-! Direct sum of the leading residue image and the image of all later layers. -/
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv
local notation "Coord" => Fin 4
variable{F G H R:ahI k}{P Q S:ahJ k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
def aKk(D:Polynomial k)(b:ℕ):=
 Submodule.mkQ (R:=k) (M:=ahJ k) (aHD D b)
def aJO(D:Polynomial k)(l a w b:ℕ):=
 (ahS k l a w).map (aKk D b)
def aJN(D:Polynomial k)(l a w b:ℕ):=
 (aBV k l a w D.natDegree).map (aKk D b)
def aJu(D:Polynomial k)(b:ℕ):=
 (aKk D b).comp (LinearMap.mulLeft k (LC (cc D)))
def aJP(D:Polynomial k)(l a w b:ℕ):=
 (ahS k l a w).map (aJu D b)
theorem aJR:(aKk D b) P=0↔P∈aHD D b:=by
 unfold aKk
 rw[←LinearMap.mem_ker,Submodule.ker_mkQ (R:=k) (M:=ahJ k) (aHD D b)]
theorem lift_apply(D:Polynomial k)(b:ℕ)(P:ahJ k):
  aJu D b P=(aKk D b) (LC (cc D)*P):=rfl
theorem aJX(hD:0<D.natDegree)(l a w b:ℕ):
  aJO D l a w b=aJN D l a w b⊔aJP D l a w b:=by
 apply le_antisymm
 · rintro _ ⟨P,hP,rfl⟩
   obtain⟨Q,hQ,S,hS,rfl⟩:=aH7 hD hP
   rw[map_add]
   exact Submodule.add_mem_sup ⟨Q,hQ,rfl⟩ ⟨S,hS,rfl⟩
 refine sup_le (Submodule.map_mono aHf) ?_
 rintro _ ⟨P,hP,rfl⟩
 exact⟨_,aIK D hP,rfl⟩
theorem aJW(hD:0<D.natDegree)(l a w b:ℕ):
  Disjoint (aJN D l a w b) (aJP D l a w b):=by
 rw[Submodule.disjoint_def]
 rintro _ ⟨P,hP,rfl⟩ ⟨Q,_,he⟩
 rw[lift_apply] at he
 rw[aJR]
 apply aJV (Q:=Q) hD hP
 rw[←aJR,map_sub,he,sub_self]
instance aJr:Module.Finite k (aJN D l a w b):=by
 unfold aJN
 infer_instance
end aaa.aab
end
end
/- AsterBannerShift71 -/
section
/-! Transfer a finite rank to another kernel presentation before specializing the polynomial module. -/
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable{M:Type} [AddCommGroup M][Module k M]
theorem aJ7(V U W:Submodule k M)(f:M →ₗ[k] M)
  (h:∀x,f x∈U↔x∈W)(hg:Module.Finite k (V.map W.mkQ)):
  Module.Finite k (V.map (U.mkQ.comp f)):=by
 refine aJ6 V _ W.mkQ fun x=> ?_
 rw[LinearMap.comp_apply,←LinearMap.mem_ker,←LinearMap.mem_ker,
  Submodule.ker_mkQ,Submodule.ker_mkQ]
 exact h x
theorem aJ8(V U W:Submodule k M)(f:M →ₗ[k] M)
  (h:∀x,f x∈U↔x∈W):
  finrank k (V.map (U.mkQ.comp f))=finrank k (V.map W.mkQ):=by
 apply adI.aIX
 intro x
 rw[LinearMap.comp_apply,←LinearMap.mem_ker,←LinearMap.mem_ker,
  Submodule.ker_mkQ,Submodule.ker_mkQ]
 exact h x
theorem finite_sup(V W:Submodule k M)(hV:Module.Finite k V)(hW:Module.Finite k W):
  Module.Finite k (V⊔W:Submodule k M):=by infer_instance
end aaa.aab
end
end
/- AsterBannerContract71 -/
section
/-! Pull a quotient constraint back through a linear substitution with a fixed subspace of multiples. -/
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable{M:Type} [AddCommGroup M][Module k M]
def contraction(U W:Submodule k M)(g:M →ₗ[k] M):=(U⊔W.map g).mkQ
theorem aJk(U W:Submodule k M)(g:M →ₗ[k] M)(x:M):
  contraction U W g x=0↔ ∃y∈W,x-g y∈U:=by
 rw[contraction,←LinearMap.mem_ker,Submodule.ker_mkQ,Submodule.mem_sup]
 constructor
 · rintro ⟨u,hu,_,⟨y,hy,rfl⟩,rfl⟩
   exact⟨y,hy,by rw[add_sub_cancel_right];exact hu⟩
 rintro ⟨y,hy,h⟩
 exact⟨_,h,_,⟨y,hy,rfl⟩,sub_add_cancel _ _⟩
theorem aJj(V U W S:Submodule k M)(g f:M →ₗ[k] M)
  (hv:Module.Finite k (V.map U.mkQ))
  (hS:∀x∈S,f x∈V)(hw:∀x∈W,g x∈V)(hg:∀x,g x∈U↔x∈U):
  finrank k (S.map ((contraction U W g).comp f))+finrank k (W.map U.mkQ)
   ≤ finrank k (V.map U.mkQ):=by
 let T:=W.map (U.mkQ.comp g)
 let z:=T.mkQ.comp U.mkQ
 have ht:T≤V.map U.mkQ:=by
  rintro _ ⟨x,hx,rfl⟩
  exact⟨_,hw x hx,rfl⟩
 have he:∀x,contraction U W g x=0↔z x=0:=by
  intro x
  change _↔T.mkQ (U.mkQ x)=0
  rw[aJk,←LinearMap.mem_ker,Submodule.ker_mkQ]
  constructor
  · rintro ⟨y,hy,hh⟩
    rw[←Submodule.ker_mkQ U,LinearMap.mem_ker,map_sub,sub_eq_zero] at hh
    exact⟨y,hy,hh.symm⟩
  rintro ⟨y,hy,hh⟩
  refine⟨y,hy,?_⟩
  rw[←Submodule.ker_mkQ U,LinearMap.mem_ker,map_sub,sub_eq_zero]
  exact hh.symm
 have hf:Module.Finite k (V.map z):=by
  unfold z
  rw[Submodule.map_comp]
  infer_instance
 have hs:S.map f≤V:=by
  rintro _ ⟨x,hx,rfl⟩
  exact hS x hx
 rw[adI.aIX _ _ (z.comp f) (fun x=>he (f x)),Submodule.map_comp,
  ←aJ8 W U U g hg]
 exact(Nat.add_le_add_right (Submodule.finrank_mono (Submodule.map_mono hs)) _).trans
  (adI.aHY V _ T ht).le
end aaa.aab
end
end
/- AsterBannerCancel71 -/
section
/-! Removing a primitive jet equation does not change translated contact. -/
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv
local notation "Coord" => Fin 4
variable{F G H R:ahI k}{P Q S:ahJ k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
theorem aJS(hH:Raw.Atom R H)(hD:D≠0)(n:ℕ):
  ¬ H∣cc D^n:=by
 intro hd
 have hg:=Raw.aFU (pow_ne_zero n (MvPolynomial.C_ne_zero.mpr hD)) hd
 rw[←map_pow,MvPolynomial.totalDegree_C] at hg
 exact hH.degree_pos.not_ge hg
theorem aJQ(hH:Raw.Atom R H)(hD:D≠0):
  LC H*P∈aHD D b↔P∈aHD D b:=by
 refine⟨fun hh i hi=> ?_,fun h=>aID h _⟩
 have h₁:=hh i hi
 rw[Polynomial.taylor_mul,Polynomial.taylor_C,Polynomial.coeff_C_mul] at h₁
 obtain⟨F,hF⟩:=h₁
 have hg:H∣cc D^(b-i)*F:=hF ▸ dvd_mul_right _ _
 obtain⟨G,rfl⟩:=(hH.prime.dvd_or_dvd hg).resolve_left (aJS hH hD _)
 refine⟨G,mul_left_cancel₀ hH.prime.ne_zero ?_⟩
 rw[hF,mul_left_comm]
theorem aba(hh:H∈box k c u u)(hc:c≤a)(hu:u≤w)
  (hP:P∈ahS k l (a-c) (w-u)):LC H*P∈ahS k l a w:=by
 obtain⟨hd,hp⟩:=ahL.mp hP
 refine ahL.mpr ⟨Polynomial.natDegree_C_mul_le _ _ |>.trans hd,fun i=> ?_⟩
 rw[Polynomial.coeff_C_mul]
 have he:=aGs hh (hp i)
 rwa[Nat.add_sub_of_le hc,Nat.add_sub_of_le hu] at he
end aaa.aab
end
end
/- AsterBannerLoss71 -/
section
/-! A closed sum for the dimensions removed by the translated-label powers. -/
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Biv
def aJx(l a w b:ℕ):=
 if b≤a then (l-b+1)*aHc (a-b) w else 0
theorem aJy(hj:j<l)(a w:ℕ):
  aJx l a w (j+1) =
   ∑x∈aru w,(l-j)*(a-atb x-j):=by
 unfold aJx
 split
 · rename_i ha
   rw[aHd,mul_sum]
   refine sum_congr rfl fun x _=>congrArg₂ Nat.mul (by omega) (by omega)
 symm
 refine sum_eq_zero fun x _=> ?_
 rw[show a-atb x-j=0 by omega,mul_zero]
theorem aKd(n:ℕ): ∑i∈range (n+1),i=(n+1).choose 2:=by
 induction n with
 | zero=>decide
 | succ n ih=>
  rw[sum_range_succ,ih,Nat.choose_succ_succ' (n+1) 1,Nat.choose_one_right,add_comm]
theorem aJ5(hn:n≤l)(hb:n≤b):
  (∑j∈range b,(l-j)*(n-j))+(n+2).choose 3 =
   (l+1)*∑i∈range (n+1),i:=by
 induction n generalizing b l with
 | zero=>simp
 | succ n ih=>
  cases b with
  | zero=>omega
  | succ b=>
   cases l with
   | zero=>omega
   | succ l=>
    have hh:=ih (l:=l) (b:=b) (by omega) (by omega)
    rw[sum_range_succ',Nat.sub_zero,Nat.sub_zero]
    simp only[Nat.succ_sub_succ_eq_sub]
    rw[show n+1+2=n+2+1 by omega,Nat.choose_succ_succ',
     show(n+2).choose 2= ∑i∈range (n+2),i from (aKd _).symm,
     sum_range_succ (n:=n+1)]
    calc
     _=((∑j∈range b,(l-j)*(n-j))+(n+2).choose 3)+
      ((l+1)*(n+1)+(∑i∈range (n+1),i)+(n+1)):=by ring
     _=_:=by rw[hh];ring
end aaa.aab
end
end
/- AsterBannerTail71 -/
section
/-! The full pole map is finite rank, with an exact recurrence over the contact depth. -/
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv
local notation "Coord" => Fin 4
variable{F G H R:ahI k}{P Q S:ahJ k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
theorem aKe(hn:D≠0)(ih:Module.Finite k (aJO D l a w b)):
  Module.Finite k (aJP D l a w (b+1)):=by
 have hs:= @aJ7 k _ (ahJ k) _ _ (ahS k l a w) (aHD D (b+1)) (aHD D b)
 have hh:=hs (LinearMap.mulLeft k (LC (cc D)))
 have hp:=hh (fun x=>aIE (b:=b) (P:=x) hn)
 have ht:=hp ih
 exact ht
theorem aKf(hn:D≠0)(l a w b:ℕ):
  finrank k (aJP D l a w (b+1))=finrank k (aJO D l a w b):=by
 have hs:= @aJ8 k _ (ahJ k) _ _ (ahS k l a w) (aHD D (b+1)) (aHD D b)
 have hh:=hs (LinearMap.mulLeft k (LC (cc D)))
 have hp:=hh (fun x=>aIE (b:=b) (P:=x) hn)
 exact hp
end aaa.aab
end
end
/- AsterBannerRank71 -/
section
/-! The full pole map is finite rank, with an exact recurrence over the contact depth. -/
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv
local notation "Coord" => Fin 4
variable{F G H R:ahI k}{P Q S:ahJ k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
theorem aJU(D:Polynomial k)(l a w:ℕ):aJO D l a w 0=⊥ := by
 apply eq_bot_iff.mpr
 rintro _ ⟨P,hP,rfl⟩
 rw[Submodule.mem_bot,aJR,aIF]
 exact Submodule.mem_top
theorem aJT(hD:0<D.natDegree)(l a w b:ℕ):
  Module.Finite k (aJO D l a w b):=by
 induction b with
 | zero=>rw[aJU];infer_instance
 | succ b ih=>
  have hn:D≠0:=Polynomial.ne_zero_of_natDegree_gt hD
  have ht:Module.Finite k (aJP D l a w (b+1)):=
   aKe hn ih
  rw[aJX hD]
  exact finite_sup (aJN D l a w (b+1)) (aJP D l a w (b+1)) aJr ht
theorem aKc(hD:0<D.natDegree)(l a w b:ℕ):
  finrank k (aJO D l a w (b+1))=
   finrank k (aJN D l a w (b+1))+finrank k (aJO D l a w b):=by
 have hn:=Polynomial.ne_zero_of_natDegree_gt hD
 have hi:=aJT hD l a w b
 have ht:Module.Finite k (aJP D l a w (b+1)):=
  aKe hn hi
 rw[aJX hD]
 have he:= @aJe k _ _ _ _ (aJN D l a w (b+1)) (aJP D l a w (b+1))
  aJr ht (aJW hD l a w (b+1))
 rw[he]
 exact congrArg (finrank k (aJN D l a w (b+1)) + ·) (aKf hn l a w b)
theorem aJs(hD:0<D.natDegree)(hl:b≤l)(a w:ℕ):
  finrank k (aJN D l a w b)+D.natDegree*aJx l a w b =
   D.natDegree*((l+1)*aHc a w):=by
 have hr:=aJt (M:=ahJ k) (aBV k l a w D.natDegree) (aHD D b)
 have hh:Function.Injective (LinearMap.mulLeft k (tangent k^b)):=
  fun _ _ h=>mul_left_cancel₀ (pow_ne_zero _ (aKi k)) h
 rw[aJ3 hD hl,ahM (k:=k) (M:=ahJ k) (N:=ahJ k) (aJ1 k l a w D.natDegree b) (f:=LinearMap.mulLeft k (tangent k^b)) hh,aHe] at hr
 change finrank k (aJN D l a w b)+finrank k (aJ1 k l a w D.natDegree b)=_ at hr
 rw[mul_left_comm D.natDegree,←hr]
 apply congrArg (Nat.add _)
 rw[aJx,aJ1]
 by_cases hh:b≤a
 · rw[ite_eq_left hh,ite_eq_left hh,aHe];ring
 rw[ite_eq_right hh,ite_eq_right hh,mul_zero,finrank_bot]
end aaa.aab
end
end
/- AsterBannerSeries71 -/
section
/-! The local deficit sums to a linear term in the two jet weights and a fixed correction. -/
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Biv
theorem aJw(hw:w≤a)(ha:a≤b)(hb:b≤l):
  (∑j∈range b,aJx l a w (j+1))+aGP a w+(l+1)*aFV a w =
   (l+1)*aFP a w:=by
 have hq: ∑j∈range b,aJx l a w (j+1) =
   ∑x∈aru w,∑j∈range b,(l-j)*(a-atb x-j):=by
  rw[sum_comm (s:=aru w)]
  exact sum_congr rfl fun j hj=>aJy ((mem_range.mp hj).trans_le hb) a w
 rw[hq,aGP,aFY,aFS,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
 refine sum_congr rfl fun x hx=> ?_
 have hp:=(aGT hx).trans hw
 have hn:a-atb x≤b:=by omega
 rw[aJ5 (hn.trans hb) hn,show a+1-atb x=a-atb x+1 by omega,
  sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_add]
end aaa.aab
end
end
/- AsterBannerTally71 -/
section
/-! Exact pole rank with the cubic deficit separated. -/
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv
local notation "Coord" => Fin 4
variable{F G H R:ahI k}{P Q S:ahJ k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
theorem aJl(hD:0<D.natDegree)(hb:b≤l)(a w:ℕ):
  finrank k (aJO D l a w b)+D.natDegree*(∑j∈range b,aJx l a w (j+1))=
   D.natDegree*(b*((l+1)*aHc a w)):=by
 induction b with
 | zero=>rw[aJU,finrank_bot,sum_range_zero,zero_mul,mul_zero,zero_add]
 | succ b ih=>
  rw[aKc hD,sum_range_succ,mul_add,add_comm (D.natDegree*_),add_add_add_comm,
   aJs hD hb,ih (by omega)]
  ring
theorem aEI(hD:0<D.natDegree)(hw:w≤a)(ha:a≤b)(hb:b≤l):
  finrank k (aJO D l a w b)+D.natDegree*((l+1)*aFP a w)=
   D.natDegree*((l+1)*(b*aHc a w+aFV a w)+aGP a w):=by
 rw[←aJw hw ha hb,mul_add,mul_add,←add_assoc,←add_assoc,aJl hD hb]
 ring
end aaa.aab
end
end
/- AsterContactDerivative71 -/
section
/-! Contact loss under differentiation in the top jet is at most one, even at singular points. -/
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
theorem aJG(α β:k)(i:Coord):
  6*aGg α*aHn α β (pderiv 3 (xx i)) =
   aGg α*pderiv 2 (aHn α β (xx i))-pderiv 3 (aHn α β (xx i)):=by
 have h₂ (j:Coord):pderiv j (2:ahI k)=0:=by rw[←map_ofNat cc,pderiv_C]
 have h₆ (j:Coord):pderiv j (6:ahI k)=0:=by rw[←map_ofNat cc,pderiv_C]
 fin_cases i<;>simp[aHp,aGe,aGg,pderiv_X,h₂,h₆]<;>ring
theorem aJF(α β:k)(F:ahI k):
  6*aGg α*aHn α β (pderiv 3 F) =
   aGg α*pderiv 2 (aHn α β F)-pderiv 3 (aHn α β F):=by
 induction F using MvPolynomial.induction_on with
 | C c=>simp
 | add F G hf hg=>
  simp only[map_add]
  linear_combination hf+hg
 | mul_X F i hf=>
  simp only[map_mul,pderiv_mul,map_add]
  linear_combination aHn α β (xx i)*hf+aHn α β F*aJG α β i
theorem aJE(i:Coord)(hh:aGg α^m∣F):
  aGg α^m∣pderiv i F:=by
 obtain⟨G,rfl⟩:=hh
 rw[aGg,←map_pow,pderiv_C_mul]
 exact dvd_mul_right ..
theorem abG[CharP k 2130706433](hh:aGg α^m∣aHn α β F):
  aGg α^(m-1)∣aHn α β (pderiv 3 F):=by
 have h:aGg α^m∣6*aGg α*aHn α β (pderiv 3 F):=by
  rw[aJF]
  exact dvd_sub (dvd_mul_of_dvd_right (aJE 2 hh) _) (aJE 3 hh)
 have h₆:=aI7 (cc)
 rw[mul_assoc] at h
 apply aHI
 rw[pow_one]
 obtain⟨q,hq⟩:=h₆.exists_left_inv
 have ht:=dvd_mul_of_dvd_right h q
 rwa[←mul_assoc,hq,one_mul] at ht
end aaa.adI
end
end
/- AsterOrbitLine71 -/
section
/-! A four-parameter perturbation using the chosen hit locator and its first three derivatives. -/
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{M:Type} [CommRing M]{T:M}{v₁:Coord→M}
def arc(v₁ x:Coord→M):Coord→M:=
 (fun i=>x 0*v₁ i)+(fun i=>x 1*tick v₁ i)+
  (fun i=>x 2*tick (tick v₁) i)+(fun i=>x 3*tick (tick (tick v₁)) i)
theorem aIu.arc(h:aIu T 0 v₁)(x:Coord→M):aIu T 0 (arc v₁ x):=by
 simpa only[mul_zero,zero_add,adI.arc] using (((h.scale (x 0)).add (h.shift.scale (x 1))).add
  (h.shift.shift.scale (x 2))).add (h.shift.shift.shift.scale (x 3))
theorem aJf(v₁ x:Coord→M):arc v₁ x =
  ![x 0*v₁ 0,x 0*v₁ 1+x 1*v₁ 0,x 0*v₁ 2+2*x 1*v₁ 1+2*x 2*v₁ 0,
   x 0*v₁ 3+3*x 1*v₁ 2+6*x 2*v₁ 1+6*x 3*v₁ 0]:=by
 ext i:1
 fin_cases i<;>simp[arc,tick]<;>ring
def aJH(P Z₀:Polynomial k):Coord→ahI k:=
 (fun i=>cc (state P i))+arc (fun i=>cc (state Z₀ i)) xx
theorem aJJ{P Z₀:Polynomial k}(hp:P.eval α=β)(hz:Z₀.eval α=0):
  aIu (aGg α) (cc (Polynomial.C β)) (aJH P Z₀):=by
 have hh:=(aI9 α P).map cc
 have he:=(aI9 α Z₀).map cc
 rw[hp] at hh
 rw[hz,map_zero,map_zero] at he
 simpa only[add_zero,aGg,aJH] using hh.add (he.arc xx)
theorem aJK[CharP k 2130706433]{P Z₀:Polynomial k}
  (hp:P.eval α=β)(hz:Z₀.eval α=0)
  (he:aGg α^m∣aHn α β F):
  aGg α^m∣aeval (aJH P Z₀) F:=
 (aJJ hp hz).as3 cc he
end aaa.adI
end
end
/- AsterUndoArc71 -/
section
/-! The triangular parametrization covers every tuple in an ideal once the zeroth locator component is a unit. -/
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{M:Type} [CommRing M]{v₀ v₁:Coord→M}{J:Ideal M}
theorem aKa{u b r:M}(hu:IsUnit u)(hb:b∈J)(hr:r∈J):
  ∃x∈J,b+u*x=r:=by
 obtain⟨t,he⟩:=hu.exists_right_inv
 refine⟨t*(r-b),Ideal.mul_mem_left _ _ (Ideal.sub_mem J hr hb),?_⟩
 rw[←mul_assoc,he,one_mul]
 ring
theorem aKl(h₀:IsUnit (v₀ 0))(h₂:IsUnit (2:M))(h₆:IsUnit (6:M))
  (hv:∀i,v₁ i∈J):∃x:Coord→M,(∀i,x i∈J)∧arc v₀ x=v₁:=by
 obtain⟨x,hx,ex⟩:=aKa h₀ (J.zero_mem) (hv 0)
 have hxi (i):=Ideal.mul_mem_right (v₀ i) J hx
 obtain⟨y,hy,ey⟩:=aKa h₀ (hxi 1) (hv 1)
 have hyi (n:M) (i):=Ideal.mul_mem_right (v₀ i) J (Ideal.mul_mem_left J n hy)
 obtain⟨z,hz,ez⟩:=aKa (h₂.mul h₀) (J.add_mem (hxi 2) (hyi 2 1)) (hv 2)
 have hzi:=Ideal.mul_mem_right (v₀ 1) J (Ideal.mul_mem_left J 6 hz)
 obtain⟨w,hw,ew⟩:=aKa (h₆.mul h₀)
  (J.add_mem (J.add_mem (hxi 3) (hyi 3 2)) hzi) (hv 3)
 refine⟨![x,y,z,w],?_,?_⟩
 · intro i
   fin_cases i
   · exact hx
   · exact hy
   · exact hz
   exact hw
 rw[aJf]
 ext i:1
 fin_cases i<;>simp
 · linear_combination ex
 · linear_combination ey
 · linear_combination ez
 linear_combination ew
end aaa.adI
end
end
/- AsterAroundArc71 -/
section
/-! Recover ordinary Taylor coefficients over the rational function field by a linear reparametrization. -/
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
def point(E:Type)[Field E][Algebra (Polynomial k) E](P:Polynomial k):Coord→E:=
 fun i=>algebraMap (Polynomial k) E (state P i)
theorem aJg{U V:Type} [CommRing U][CommRing V]
  (φ:U →+* V)(f g:Coord→U)(i:Coord):
  φ (arc f g i)=arc (φ ∘ f) (φ ∘ g) i:=by
 rw[aJf,aJf]
 fin_cases i<;>simp[map_ofNat]
theorem arrange{P Z₀:Polynomial k}(y:Coord→MvPolynomial Coord E)
  (hy:arc (fun i=>CE (point E Z₀ i)) y=XE)(F:ahI k):
  aeval y (toE (aeval (aJH P Z₀) F))=around (point E P) (toE F):=by
 induction F using MvPolynomial.induction_on with
 | C p=>simp[around]
 | add P Q hp hq=>simp only[map_add,hp,hq]
 | mul_X Q i hq=>
  simp only[map_mul,hq,map_X,aeval_X]
  congr 1
  rw[aJH,Pi.add_apply,map_add,map_add,map_C,aeval_C,algebraMap_eq,
   aJg,←AlgHom.coe_toRingHom,aJg]
  have hC:((aeval y:MvPolynomial Coord E →ₐ[E] MvPolynomial Coord E):MvPolynomial Coord E →+* MvPolynomial Coord E) ∘ (toE ∘ fun i=>cc (state Z₀ i)) =
    (fun i=>CE (point E Z₀ i)):=by
   ext i:1
   simp[point]
  have hX:((aeval y:MvPolynomial Coord E →ₐ[E] MvPolynomial Coord E):MvPolynomial Coord E →+* MvPolynomial Coord E) ∘ (toE ∘ xx)=y:=by
   ext i:1
   simp
  rw[hC,hX,hy,around,aeval_X]
  rfl
theorem inverse[CharP k 2130706433]{Z₀:Polynomial k}(hz:Z₀≠0):
  ∃y:Coord→MvPolynomial Coord E,(∀i,y i∈idealOfVars Coord E) ∧
   arc (fun i=>CE (point E Z₀ i)) y=XE:=by
 refine aKl ?_ ?_ (aI7 ((CE).comp ν)) ?_
 · exact(isUnit_iff_ne_zero.mpr ((map_ne_zero_iff ν (IsFractionRing.injective ..)).mpr hz)).map CE
 · have hh:(2:k)≠0:=by
    simpa using (CharP.cast_eq_zero_iff k 2130706433 2).not.mpr (by decide)
   simpa only[map_ofNat] using (isUnit_iff_ne_zero.mpr hh).map (((CE).comp ν).comp Polynomial.C)
 exact fun i=>Ideal.subset_span ⟨i,rfl⟩
end aaa.adI
end
end
/- AsterTiltBound71 -/
section
/-! Signed coefficient heights after introducing the four locator parameters. -/
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def aJd(g h:ℕ)(F:ahI k):=
 ∀x:Shape,(F.coeff x).natDegree≤h+g*x.degree
variable{g:ℕ}
theorem aJd.mono(hf:aJd g h F)(hh:h≤ m):
  aJd g m F:=fun x=>(hf x).trans (Nat.add_le_add_right hh _)
theorem aJd.add(hf:aJd g h F)(ht:aJd g h G):
  aJd g h (F+G):=by
 intro x
 rw[AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
 exact Polynomial.natDegree_add_le_of_degree_le (hf x) (ht x)
theorem aJd.mul(hf:aJd g h F)(ht:aJd g m G):
  aJd g (h+m) (F*G):=by
 intro x
 rw[MvPolynomial.coeff_mul]
 apply Polynomial.natDegree_sum_le_of_forall_le
 rintro ⟨i,j⟩ hij
 have he:i+j=x:=mem_antidiagonal.mp hij
 subst x
 rw[map_add,mul_add]
 exact Polynomial.natDegree_mul_le.trans ((Nat.add_le_add (hf i) (ht j)).trans (by omega))
theorem aJd.const{P:Polynomial k}(hp:P.natDegree≤h)(g:ℕ):
  aJd g h (cc P):=by
 intro x
 rw[MvPolynomial.coeff_C]
 split
 · exact hp.trans (Nat.le_add_right ..)
 simp
theorem aJd.num(g r:ℕ):aJd g 0 (r:ahI k):=by
 simpa only[map_natCast] using aJd.const
  (P:=Polynomial.C (r:k)) (show(Polynomial.C (r:k)).natDegree≤0 by simp) g
theorem aJd.pow(hf:aJd g h F)(n:ℕ):
  aJd g (h*n) (F^n):=by
 induction n with
 | zero=>simpa only[pow_zero,mul_zero,Nat.cast_one] using aJd.num (k:=k) g 1
 | succ n ih=>
  rw[pow_succ,mul_add,mul_one]
  exact ih.mul hf
theorem aJd.sum{ι:Type}{s:Finset ι}{f:ι→ahI k}
  (hf:∀i∈s,aJd g h (f i)):
  aJd g h (∑i∈s,f i):=by
 intro x
 rw[MvPolynomial.coeff_sum]
 apply Polynomial.natDegree_sum_le_of_forall_le
 exact fun i hi=>hf i hi x
theorem aJd.coord{P:Polynomial k}(hp:P.natDegree≤h+g)(i:Coord):
  aJd g h (xx i*cc P):=by
 intro x
 rw[mul_comm,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_X]
 split
 · rename_i he
   rw[←he,mul_one,Finsupp.degree_single,mul_one]
   exact hp
 simp
end aaa.adI
end
end
/- AsterArcHeight71 -/
section
/-! Control the extra height from the locator independently on each homogeneous part. -/
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{P Z₀:Polynomial k}
theorem aKb(hp:P.natDegree≤d)(i:Coord):(state P i).natDegree≤d:=by
 have ht {Q:Polynomial k} (hq:Q.natDegree≤d):
   (Polynomial.derivative Q).natDegree≤d:=
  (Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le ..).trans hq)
 fin_cases i
 · exact hp
 · exact ht hp
 · exact ht (ht hp)
 · exact ht (ht (ht hp))
theorem aJd.scale(hf:aJd g h F)(m:ℕ):
  aJd g h ((m:ahI k)*F):=by
 simpa only[zero_add] using (aJd.num g m).mul hf
theorem aJI(hp:P.natDegree≤d)(hz:Z₀.natDegree≤d+g)(i:Coord):
  aJd g d (aJH P Z₀ i):=by
 have hl (i j:Coord):=aJd.coord (aKb hz j) i
 rw[aJH,Pi.add_apply,aJf]
 apply(aJd.const (aKb hp i) _).add
 fin_cases i
 · exact hl 0 0
 · exact(hl 0 1).add (hl 1 0)
 · simp only[mul_assoc]
   exact_mod_cast
    ((hl 0 2).add ((hl 1 1).scale 2)).add ((hl 2 0).scale 2)
 · simp only[mul_assoc]
   exact_mod_cast
    (((hl 0 3).add ((hl 1 2).scale 3)).add ((hl 2 1).scale 6)).add ((hl 3 0).scale 6)
theorem aJL(hp:P.natDegree≤d)(hz:Z₀.natDegree≤d+g)
  (hf:altitude d F≤h):aJd g h (aeval (aJH P Z₀) F):=by
 have ht:=aJI hp hz
 rw[F.as_sum,map_sum]
 refine aJd.sum fun x hx=> ?_
 have he:=aFw.mp hf x hx
 rw[adW,mul_add,mul_add,mul_add,←add_assoc,←add_assoc,←add_assoc] at he
 rw[aGq]
 simp only[map_mul,map_pow,aeval_C,aeval_X,algebraMap_eq]
 exact(((((aJd.const (P:=F.coeff x) le_rfl g).mul ((ht 0).pow _)).mul
  ((ht 1).pow _)).mul ((ht 2).pow _)).mul ((ht 3).pow _)).mono he
end aaa.adI
end
end
/- AsterArcZero71 -/
section
/-! Divisibility at distinct pins forces the low homogeneous coefficients to vanish. -/
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{ι:Type}{pin msg:ι→k}
variable{g:ℕ}{P:Polynomial k}{J:Finset ι}
theorem aJC(hi:Function.Injective pin)
  (hF:∀i∈J,aGg (pin i)^m∣F)(x:Shape):
  (akH pin J)^m∣F.coeff x:=by
 rw[akH,←Finset.prod_pow]
 apply Finset.prod_dvd_of_coprime
 · intro i _ j _ hij
   exact(Polynomial.pairwise_coprime_X_sub_C hi hij).pow_left.pow_right
 intro i hi
 have he:=hF i hi
 rw[aGg,←map_pow,C_dvd_iff_dvd_coeff] at he
 exact he x
theorem aJD(hi:Function.Injective pin)
  (hF:∀i∈J,aGg (pin i)^m∣F)(ht:aJd g h F)
  (hx:h+g*x.degree<J.card*m):F.coeff x=0:=by
 by_contra he
 have hh:=Polynomial.natDegree_le_of_dvd (aJC hi hF x) he
 rw[Polynomial.natDegree_pow,akI,mul_comm] at hh
 exact hx.not_ge (hh.trans (ht x))
theorem aJM[CharP k 2130706433](hi:Function.Injective pin)
  (hp:P.natDegree≤d)(hz:J.card=d+g)(akt:∀i∈J,P.eval (pin i)=msg i)
  (hf:altitude d F≤h)(ha:accepts pin msg m F)
  (hx:h+g*x.degree<J.card*m):
  (aeval (aJH P (akH pin J)) F).coeff x=0:=by
 refine aJD hi (fun i hj=>aJK (akt i hj)
  ((akJ pin J hi i).mpr hj) (ha i)) ?_ hx
 exact aJL hp (by rw[akI,hz]) hf
end aaa.adI
end
end
/- AsterContactOrder71 -/
section
/-! A polynomial with sufficient physical contact vanishes to the required order at every designated state. -/
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{ι:Type}{pin msg:ι→k}
variable[CharP k 2130706433]{g:ℕ}{P Z₀:Polynomial k}{J:Finset ι}
theorem aJB(hz:Z₀≠0)
  (hf:∀x:Shape,x.degree<n→(aeval (aJH P Z₀) F).coeff x=0):
  toE F∈afE (point E P) n:=by
 obtain⟨y,hy,he⟩:=inverse (E:=E) hz
 change around (point E P) (toE F)∈idealOfVars Coord E^n
 rw[←arrange y he]
 refine apm (F:=aeval y) (fun i=>by rw[aeval_X];exact hy i) ?_
 rw[mem_pow_idealOfVars_iff']
 intro x hx
 rw[coeff_map,hf x hx,map_zero]
theorem aJA(hi:Function.Injective pin)
  (hp:P.natDegree≤d)(hz:J.card=d+g)(akt:∀i∈J,P.eval (pin i)=msg i)
  (hf:altitude d F+g*j< m*J.card)(ha:accepts pin msg m F):
  toE F∈afE (point E P) (j+1):=by
 refine aJB (aJv pin J) fun x hx=>
  aJM hi hp hz akt le_rfl ha ?_
 rw[mul_comm J.card]
 exact(Nat.add_le_add_left (Nat.mul_le_mul_left g (Nat.le_of_lt_succ hx)) _).trans_lt hf
end aaa.adI
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
section
/- AsterPhysicalRead71 -/
section
/-! Evaluate on actual jets before passing to the rational function field. Differentiation saves one jet degree in the physical height. -/
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{P:Polynomial k}
theorem aKZ(hp:P.natDegree≤d)(F:ahI k):
  (eval (state P) F).natDegree≤altitude d F:=by
 conv=>lhs;rw[F.as_sum,map_sum]
 apply Polynomial.natDegree_sum_le_of_forall_le
 intro x hx
 rw[eval_monomial,Finsupp.prod]
 refine Polynomial.natDegree_mul_le.trans (le_trans ?_ (af6 d F x hx))
 refine Nat.add_le_add_left ((Polynomial.natDegree_prod_le _ _).trans ?_) _
 rw[Finsupp.degree_eq_sum,mul_sum]
 have hh (i:Coord):=Polynomial.natDegree_pow_le_of_le (x i) (aKb hp i)
 refine(sum_le_sum_of_subset (Finset.subset_univ x.support)).trans
  (sum_le_sum fun i _=> ?_)
 simpa only[mul_comm] using hh i
theorem aKW(i:Coord)(hF:pderiv i F≠0)(d:ℕ):
  altitude d (pderiv i F)+d≤altitude d F:=by
 have hh (x:Shape) (hx:x∈(pderiv i F).support):
   ((pderiv i F).coeff x).natDegree+d*x.degree+d≤altitude d F:=by
  have he:=mem_support_iff.mp hx
  rw[coeff_pderiv] at he ⊢
  have hf:=af6 d F _ (mem_support_iff.mpr (left_ne_zero_of_mul he))
  rw[map_add Finsupp.degree,Finsupp.degree_single,mul_add,mul_one,←add_assoc] at hf
  refine(Nat.add_le_add_right (Nat.add_le_add_right ?_ _) _).trans hf
  have hx':((x i:Polynomial k)+1).natDegree=0:=by
   rw[←map_natCast (Polynomial.C (R:=k)),←map_one (Polynomial.C (R:=k)),←map_add]
   exact Polynomial.natDegree_C _
  exact Polynomial.natDegree_mul_le.trans (by rw[hx',add_zero])
 obtain⟨x,hx⟩:=support_nonempty.mpr hF
 have hd:d≤altitude d F:=(Nat.le_add_left ..).trans (hh _ hx)
 apply(Nat.le_sub_iff_add_le hd).mp
 exact aFw.mpr fun x hx=>(Nat.le_sub_iff_add_le hd).mpr (hh _ hx)
theorem aK0(P:Polynomial k)(F:ahI k):
  eval (point E P) (toE F)=ν (eval (state P) F):=by
 induction F using MvPolynomial.induction_on with
 | C p=>rw[map_C,eval_C,eval_C]
 | add F G hf hg=>simp only[map_add,hf,hg]
 | mul_X F i hf=>rw[map_mul,map_mul,hf,map_X,eval_X,map_mul,map_mul,eval_X];rfl
theorem aK2:
  eval (point E P) (toE F)=0↔eval (state P) F=0:=by
 rw[aK0,map_eq_zero_iff ν (IsFractionRing.injective ..)]
theorem aK1[CharP k 2130706433](hp:P.eval α=β)
  (hh:aGg α^m∣aHn α β F):aGn α^m∣eval (state P) F:=by
 have ht:=aI9 α P
 rw[hp] at ht
 exact aIu.as3 (RingHom.id (Polynomial k)) ht hh
end aaa.adI
end
end
/- AsterRootWeights71 -/
section
/-! A regular hit set has a controlled sum of contact orders, by evaluating the separant on the actual jets. -/
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{P:Polynomial k}{μ:ι→ℕ}
theorem aLh(hi:Function.Injective pin)(hn:P≠0)
  (hh:∀i∈J,aGn (pin i)^(μ i)∣P):
  ∑i∈J,μ i≤P.natDegree:=by
 have hd: ∏i∈J,aGn (pin i)^(μ i)∣P:=by
  refine prod_dvd_of_coprime ?_ hh
  exact fun _ _ _ _ he=>(Polynomial.pairwise_coprime_X_sub_C hi he).pow_left.pow_right
 have ht:=Polynomial.natDegree_le_of_dvd hd hn
 rw[Polynomial.natDegree_prod_of_monic _ _
  (fun i _=>(Polynomial.monic_X_sub_C _).pow _)] at ht
 simpa only[aGn,Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one] using ht
theorem aLp(J:Finset ι)(μ:ι→ℕ)(e m:ℕ):
  m*J.card≤(∑i∈J,(m-e*μ i))+e*∑i∈J,μ i:=by
 rw[mul_sum,←sum_add_distrib,mul_comm m,←smul_eq_mul,←sum_const]
 exact sum_le_sum fun i _=>by omega
theorem aLo(J:Finset ι)(μ:ι→ℕ):
  ∑i∈J,μ i≤(∑i∈J,(μ i-1))+J.card:=by
 have ht:J.card= ∑_∈J,(1:ℕ):=by simp
 rw[ht,←sum_add_distrib]
 exact sum_le_sum fun i _=>by omega
variable[CharP k 2130706433]
theorem aK3(hi:Function.Injective pin)
  (hp:P.natDegree≤d)(akt:∀i∈J,P.eval (pin i)=msg i)
  (hh:∀i,ajj (pin i) (msg i) H (μ i))
  (hs:eval (state P) (pderiv 3 H)≠0):
  (∑i∈J,μ i)+d≤altitude d H+J.card:=by
 have hn:pderiv 3 H≠0:=fun he=>hs (by rw[he,map_zero])
 have ht:=aLh (J:=J) (μ:=fun i=>μ i-1) hi hs
  (fun i h=>aK1 (akt i h) (abG (hh i).divides))
 have he:=(Nat.add_le_add_right (ht.trans (aKZ hp _)) d).trans (aKW 3 hn d)
 have hh':=aLo J μ
 omega
end aaa.adI
end
end
/- AsterPhysicalQuotient71 -/
section
/-! The dimension charged for global multiples uses the exact physical height and both exact jet degrees. -/
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
def auB(H:ahI k)(a w d n:ℕ):=
 (awu k (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H) d
  (n-altitude d H)).map (LinearMap.mulLeft k H)
instance aKU:Module.Finite k (auB H a w d n):=by
 unfold auB
 infer_instance
theorem aKT(H:ahI k)(a w d n:ℕ):
  finrank k (auB H a w d n) ≤
   aFJ (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H) d (n-altitude d H):=by
 rw[←aGy k]
 exact Submodule.finrank_map_le ..
theorem aKw(hF:F∈awu k a w w d n)(hd:H∣F):
  F∈auB H a w d n:=by
 by_cases h₀:F=0
 · rw[h₀]
   exact zero_mem _
 obtain⟨x,hx⟩:=support_nonempty.mpr h₀
 have hn:=(Nat.zero_le _).trans_lt (aGx.mp hF _ hx).2
 obtain⟨G,rfl⟩:=hd
 obtain⟨h₁,h₂⟩:=mul_ne_zero_iff.mp h₀
 obtain⟨hb,hh⟩:=(aGA hn).mp hF
 rw[aF7,totalDegree_mul_of_isDomain h₁ h₂,aGc h₁ h₂] at hb
 rw[aFy h₁ h₂] at hh
 refine⟨G,(aGA (by omega)).mpr ⟨aF7.mpr ⟨by omega,by omega⟩,by omega⟩,rfl⟩
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{r₀:ι→ℕ}
theorem aKX{δ:ℕ}(h₁:∀i,finrank k ((awu k a w w d n).map
  (aIr H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (r₀ i)))≤δ)
  (h₂:Fintype.card ι*δ+aFJ (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H)
   d (n-altitude d H)<aFJ a w w d n):
  ∃F∈awu k a w w d n,¬H∣F∧ ∀i,∃G,aGg (pin i)^(r₀ i) ∣
   aHn (pin i) (msg i) (F-H*G):=by
 by_contra! h
 let f (i:ι):=aIr H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (r₀ i)
 have he:∀F∈awu k a w w d n,(∀i,f i F=0)→F∈auB H a w d n:=by
  intro F hF hh
  apply aKw hF
  by_contra hn
  obtain⟨i,hi⟩:=h F hF hn
  obtain⟨G,_,hg⟩:=aIt.mp (hh i)
  exact hi G hg
 let T (i:ι):=Image (pin i) (r₀ i) ⧸ shadow H (pin i) (msg i)
   (a-H.totalDegree) (w-Raw.index H) (r₀ i)
 let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
 let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
 have ht:=aHb (V:=awu k a w w d n) (W:=auB H a w d n)
  (P:=T) f he
 rw[aGy] at ht
 apply h₂.not_ge
 refine ht.trans (Nat.add_le_add ?_ (aKT ..))
 rw[←card_univ,←smul_eq_mul,←sum_const]
 exact sum_le_sum fun i _=>h₁ i
end aaa.adI
end
end
/- AsterReadQuotient71 -/
section
/-! A local congruence modulo the common equation can be evaluated with its own representative at each pin. -/
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{P:Polynomial k}{μ:ι→ℕ}
def aKr(pin msg:ι→k)(μ:ι→ℕ)(H F:ahI k):=
 ∀i,∃G,aGg (pin i)^(μ i)∣aHn (pin i) (msg i) (F-H*G)
def ajr(d L m e:ℕ):=m*178276-e*(L+178276-d)
variable[CharP k 2130706433]
theorem aKY(hi:Function.Injective pin)(hp:P.natDegree≤d)
  (akt:∀i∈J,P.eval (pin i)=msg i)
  (hF:aKr pin msg μ H F)(hz:eval (state P) H=0)
  (ht:altitude d F < ∑i∈J,μ i):
  eval (state P) F=0:=by
 by_contra he
 refine ht.not_ge ((aLh hi he ?_).trans (aKZ hp F))
 intro i hi
 obtain⟨G,hG⟩:=hF i
 have hh:=aK1 (akt i hi) hG
 rwa[map_sub,map_mul,hz,zero_mul,sub_zero] at hh
theorem aK4(hi:Function.Injective pin)(hp:P.natDegree≤d)
  (akt:∀i∈J,P.eval (pin i)=msg i)(hc:J.card=178276)
  (hh:∀i,ajj (pin i) (msg i) H (μ i))
  (hF:aKr pin msg (fun i=>m-e*μ i) H F)
  (hz:eval (state P) H=0)(hs:eval (state P) (pderiv 3 H)≠0)
  (ht:altitude d F<ajr d (altitude d H) m e):
  eval (state P) F=0:=by
 have he:=aK3 hi hp akt hh hs
 rw[hc] at he
 have hw:=Nat.mul_le_mul_left e
  (show ∑i∈J,μ i≤altitude d H+178276-d by omega)
 have hx:=aLp J μ e m
 rw[hc] at hx
 apply aKY hi hp akt hF hz
 unfold ajr at ht
 omega
end aaa.adI
end
end
/- AsterGridMeter71 -/
section
/-! A uniform tariff for the local quotients and its interpolation consequence. -/
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{ι:Type}{pin msg:ι→k}
structure aKn(b u a w m e δ:ℕ):Prop where
 size:b≤a
 width:u≤w
 high:∃n,m≤n∧Balanced (a-b) (w-u) n
 aKP:∀j≤b+u,
  cost a w w (m-e*j)≤δ+cost (a-b) (w-u) (w-u) (m-(e+1)*j)
def aKm(d L b u a w m e δ:ℕ):=
 let n:=ajr d L m e
 262144*δ+aFJ (a-b) (w-u) (w-u) d (n-L)<aFJ a w w d n
variable{δ:ℕ} [CharP k 2130706433]
theorem aKn.fee(h:aKn H.totalDegree (Raw.index H) a w m e δ)
  (hH:Atom R H)(hp:ajj α β H j)(d n:ℕ):
  finrank k ((awu k a w w d n).map
   (aIr H α β (a-H.totalDegree) (w-Raw.index H) (m-e*j)))≤δ:=by
 obtain⟨t,ht,hb⟩:=h.high
 have hh:=aIs (H:=H) (aF7.mpr ⟨le_rfl,le_rfl⟩)
  h.size h.width hp hb (show m-e*j-j≤t by omega)
  (awu k a w w d n) aGw
 have hl:=h.aKP j (aHV hH hp.divides)
 rw[Nat.succ_mul,←Nat.sub_sub] at hl
 exact Nat.le_of_add_le_add_right (hh.trans hl)
theorem aKn.pick[Fintype ι]{μ:ι→ℕ}(h:aKn H.totalDegree (Raw.index H) a w m e δ)
  (hH:Atom R H)(hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144)
  (hg:aKm d (altitude d H) H.totalDegree (Raw.index H) a w m e δ):
  ∃F∈awu k a w w d (ajr d (altitude d H) m e),
   ¬H∣F∧aKr pin msg (fun i=>m-e*μ i) H F:=
 aKX (r₀:=fun i=>m-e*μ i) (fun i=>h.fee hH (hp i) _ _) (by rw[hc];exact hg)
end aaa.adI
end
end
/- AsterBannerReserve71 -/
section
/-! Remaining coefficient space after the independent grid conditions have been imposed. -/
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv
local notation "Coord" => Fin 4
variable{F G H R:ahI k}{P Q S:ahJ k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
variable{ι:Type}{pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
def aK5(pin msg:ι→k)(μ:ι→ℕ)(H:ahI k)(a w d n:ℕ):Submodule k (ahI k) where
 carrier:={F | F∈awu k a w w d n∧aKr pin msg μ H F}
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
theorem aKF:F∈aK5 pin msg μ H a w d n↔
  F∈awu k a w w d n∧aKr pin msg μ H F:=Iff.rfl
theorem aK7:aK5 pin msg μ H a w d n≤awu k a w w d n:=
 fun _ hf=>hf.1
instance aKy:Module.Finite k (aK5 pin msg μ H a w d n):=
 Submodule.finiteDimensional_of_le aK7
variable[Fintype ι]
theorem aK6[CharP k 2130706433](h:aKn H.totalDegree (Raw.index H) a w m e δ)
  (hH:Raw.Atom R H)(hp:∀i,ajj (pin i) (msg i) H (μ i))
  (hc:Fintype.card ι=262144)(d n:ℕ):
  aFJ a w w d n≤262144*δ+finrank k (aK5 pin msg (fun i=>m-e*μ i) H a w d n):=by
 let f (i:ι):=aIr H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (m-e*μ i)
 let T (i:ι):=Image (pin i) (m-e*μ i) ⧸ shadow H (pin i) (msg i)
  (a-H.totalDegree) (w-Raw.index H) (m-e*μ i)
 let _:∀i,AddCommGroup (T i):=fun i=>by unfold T;infer_instance
 let _:∀i,Module k (T i):=fun i=>by unfold T;infer_instance
 have ht:=aHb (V:=awu k a w w d n)
  (W:=aK5 pin msg (fun i=>m-e*μ i) H a w d n) (P:=T) f (by
   intro F hF hh
   refine aKF.mpr ⟨hF,fun i=> ?_⟩
   obtain⟨G,_,hg⟩:=aIt.mp (hh i)
   exact⟨G,hg⟩)
 rw[aGy] at ht
 refine ht.trans (Nat.add_le_add_right ?_ _)
 rw[←hc,←card_univ,←smul_eq_mul,←sum_const]
 exact sum_le_sum fun i _=>h.fee hH (hp i) d n
end aaa.aab
end
end
/- AsterBannerCurtail71 -/
section
/-! Lower bound for the space satisfying the contracted constraint. -/
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable{M:Type} [AddCommGroup M][Module k M]
def aKs(U W S:Submodule k M)(g f:M →ₗ[k] M):=
 S⊓LinearMap.ker ((contraction U W g).comp f)
theorem aKE(U W S:Submodule k M)(g f:M →ₗ[k] M)(x:M):
  x∈aKs U W S g f↔x∈S∧ ∃y∈W,f x-g y∈U:=by
 rw[aKs,Submodule.mem_inf,LinearMap.mem_ker,LinearMap.comp_apply,aJk]
theorem aKt(V U W S:Submodule k M)(g f:M →ₗ[k] M)
  (hv:Module.Finite k (V.map U.mkQ))(hs:Module.Finite k S)
  (hS:∀x∈S,f x∈V)(hw:∀x∈W,g x∈V)(hg:∀x,g x∈U↔x∈U):
  finrank k S+finrank k (W.map U.mkQ)
   ≤ finrank k (V.map U.mkQ)+finrank k (aKs U W S g f):=by
 have hr:=aJj V U W S g f hv hS hw hg
 have hf:Module.Finite k (aKs U W S g f):=
  Submodule.finiteDimensional_of_le (inf_le_left:aKs U W S g f≤S)
 have ht:=adI.aFO (V:=S) (W:=aKs U W S g f) ((contraction U W g).comp f)
  (fun _ hx he=>⟨hx,LinearMap.mem_ker.mpr he⟩)
 omega
end aaa.aab
end
end
/- AsterBannerArchive71 -/
section
/-! Interpolation on the grid and at the common pole, modulo local multiples. -/
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv
local notation "Coord" => Fin 4
variable{F G H R:ahI k}{P Q S:ahJ k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
variable{ι:Type}{pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
def aKo(pin msg:ι→k)(μ:ι→ℕ)(H:ahI k)(D:Polynomial k)
  (π:ahJ k →ₗ[k] ahJ k)(l a w d n:ℕ):=
 aKs (k:=k) (M:=ahJ k) (aHD D a) (ahS k l (a-H.totalDegree) (w-Raw.index H))
  (ahN l (aK5 pin msg μ H a w d n)) (LinearMap.mulLeft k (LC H)) π
theorem aKC:P∈aKo pin msg μ H D π l a w d n↔
  P∈ahN l (aK5 pin msg μ H a w d n) ∧
   ∃Q∈ahS k l (a-H.totalDegree) (w-Raw.index H),π P-LC H*Q∈aHD D a:=by
 unfold aKo
 exact aKE (M:=ahJ k) (aHD D a) (ahS k l (a-H.totalDegree) (w-Raw.index H))
  (ahN l (aK5 pin msg μ H a w d n)) (LinearMap.mulLeft k (LC H)) π P
theorem ajl:aKo pin msg μ H D π l a w d n≤aGB k l a w d n:=
 fun _ hp=>afg le_rfl aK7 (aKC.mp hp).1
instance aKx:Module.Finite k (aKo pin msg μ H D π l a w d n):=
 Submodule.finiteDimensional_of_le (K:=k) (V:=ahJ k) ajl
theorem aKp(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (ha:H.totalDegree≤a)(hw:Raw.index H≤w)
  (hp:∀P∈ahS k l a w,π P∈ahS k l a w)
  (pin msg:ι→k)(μ:ι→ℕ)(d n:ℕ):
  (l+1)*finrank k (aK5 pin msg μ H a w d n)+
    finrank k (aJO D l (a-H.totalDegree) (w-Raw.index H) a) ≤
   finrank k (aJO D l a w a)+finrank k (aKo pin msg μ H D π l a w d n):=by
 have hs:= @aKt k _ (ahJ k) _ _ (ahS k l a w) (aHD D a)
  (ahS k l (a-H.totalDegree) (w-Raw.index H)) (ahN l (aK5 pin msg μ H a w d n))
 have h₁:=hs (LinearMap.mulLeft k (LC H)) π
 have h₂:=h₁ (aJT hD l a w a) (ahP (l:=l) (V:=aK5 pin msg μ H a w d n))
 have h₃:=h₂ (fun P hP=>hp P (afg le_rfl (aK7.trans aGw) hP))
 have h₄:=h₃ (fun P hP=>aba (H:=H) (aF7.mpr ⟨le_rfl,le_rfl⟩) ha hw hP)
 have h₅:=h₄ (fun P=>aJQ (P:=P) (b:=a) hh (Polynomial.ne_zero_of_natDegree_gt hD))
 rw[←ahO]
 exact h₅
end aaa.aab
end
end
/- AsterBannerMoney71 -/
section
/-! Accounting identity for the two local ranks and the two physical dimensions. -/
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open Biv
def amv(l a w b u n L h:ℕ):=
 (l+1)*(n*aHc a w+L*aHc (a-b) (w-u)+131071*aFP (a-b) (w-u)+
  h*aFV (a-b) (w-u))+h*aGP (a-b) (w-u)
def aDc(l a w b u n h δ c:ℕ):=
 (l+1)*(n*aHc (a-b) (w-u)+131071*aFP a w+h*aFV a w+262144*δ+c)+h*aGP a w
theorem aKV(z a n L h δ c x y t s v r C₀ C₁ T₀ T₁ P₀ P₁ E₀ E₁:ℕ)
  (h₁:(n+h*a)*C₀≤x+(131071+h)*T₀)
  (h₂:(n+h*a)*C₁=y+(131071+h)*T₁+L*C₁)
  (h₃:t+h*(z*T₀)=h*(z*(a*C₀+P₀)+E₀))
  (h₄:s+h*(z*T₁)=h*(z*(a*C₁+P₁)+E₁))
  (h₅:x≤262144*δ+v)(h₆:z*v+s≤t+r)
  (h₇:z*(n*C₁+131071*T₀+h*P₀+262144*δ+c)+h*E₀ <
   z*(n*C₀+L*C₁+131071*T₁+h*P₁)+h*E₁):
  z*c+z*y<r:=by
 have hu:=Nat.mul_le_mul_left z (h₁.trans (Nat.add_le_add_right h₅ _))
 have hv:=congrArg (z * ·) h₂
 clear h₁ h₂ h₅
 ring_nf at hu hv h₃ h₄ h₆ h₇ ⊢
 omega
end aaa.aab
end
end
/- AsterBannerSurplus71 -/
section
/-! Positive surplus over a prescribed layer budget after charging all global multiples. -/
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv
local notation "Coord" => Fin 4
variable{F G H R:ahI k}{P Q S:ahJ k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
variable{ι:Type}{pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
open Raw
theorem aK8{L:ℕ}(hn:L+131071*(a-b)≤n)(w h:ℕ):
  (n+h*a)*aHc (a-b) w =
   aFJ (a-b) w w (131071+h) (n+h*a-L)+(131071+h)*aFP (a-b) w+L*aHc (a-b) w:=by
 have he:(131071+h)*(a-b)≤n+h*a-L:=by
  rw[add_mul]
  have:=Nat.mul_le_mul_left h (Nat.sub_le a b)
  omega
 rw[←aGk he,←add_mul,Nat.sub_add_cancel (by omega)]
variable[Fintype ι][CharP k 2130706433]
theorem ajm(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (ha:w≤a)(hw:w-Raw.index H≤a-H.totalDegree)(hl:a≤l)
  (hp:∀P∈ahS k l a w,π P∈ahS k l a w)
  (hf:∀i,ajj (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hM:aKn H.totalDegree (Raw.index H) a w m e δ)
  (hn:altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
  (hg:aDc l a w H.totalDegree (Raw.index H) n D.natDegree δ c <
   amv l a w H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree):
  (l+1)*c+(l+1)*aFJ (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H)
   (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
   finrank k (aKo pin msg (fun i=>m-e*μ i) H D π l a w (131071+D.natDegree)
    (n+D.natDegree*a)):=by
 let h:=D.natDegree
 let L:=altitude (131071+h) H
 let b:=H.totalDegree
 let u:=Raw.index H
 have h₁:=aGm a w (131071+h) (n+h*a)
 have h₂:=aK8 hn (w-u) h
 have h₃:=aEI hD ha le_rfl hl
 have h₄:=aEI hD hw (Nat.sub_le _ _) hl
 have h₅:=aK6 hM hh hf hc (131071+h) (n+h*a)
 have h₆:=aKp hh hD hM.size hM.width hp pin msg (fun i=>m-e*μ i)
  (131071+h) (n+h*a)
 exact aKV (l+1) a n L h δ c _ _ _ _ _ _ (aHc a w) (aHc (a-b) (w-u))
  (aFP a w) (aFP (a-b) (w-u)) (aFV a w) (aFV (a-b) (w-u))
  (aGP a w) (aGP (a-b) (w-u)) h₁ h₂ h₃ h₄ h₅ h₆ hg
end aaa.aab
end
end
/- AsterBannerCeiling71 -/
section
/-! Physical height modulo any polynomial multiple of the static equation. -/
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv
local notation "Coord" => Fin 4
variable{F G H R:ahI k}{P Q S:ahJ k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
theorem aLj(D:Polynomial k)(hF:F∈awu k a w w d n)
  (hd:n=0∨D.natDegree+n≤m):cc D*F∈awu k a w w d m:=by
 refine aGx.mpr fun x hx=> ?_
 have h:=MvPolynomial.mem_support_iff.mp hx
 rw[MvPolynomial.coeff_C_mul] at h
 obtain⟨hb,hh⟩:=aGx.mp hF x (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul h))
 refine⟨hb,?_⟩
 rw[MvPolynomial.coeff_C_mul]
 have:=Polynomial.natDegree_mul_le (p:=D) (q:=F.coeff x)
 omega
theorem aLk(D:Polynomial k)(hP:P∈aGB k l a w d n)
  (hd:n=0∨D.natDegree+n≤m):LC (cc D)*P∈aGB k l a w d m:=by
 obtain⟨h₁,h₂⟩:=ag5.mp hP
 refine ag5.mpr ⟨(Polynomial.natDegree_C_mul_le ..).trans h₁,fun i=> ?_⟩
 rw[Polynomial.coeff_C_mul]
 exact aLj _ (h₂ i) hd
def af6(H:ahI k)(l a w d n:ℕ):Submodule k (ahJ k):=
 aGB k l a w d n⊔(Ideal.span {LC H}).restrictScalars k
theorem aKD:P∈af6 H l a w d n↔
  ∃Q∈aGB k l a w d n,LC H∣P-Q:=by
 rw[af6,Submodule.mem_sup]
 constructor
 · rintro ⟨Q,hQ,R,hR,rfl⟩
   exact⟨Q,hQ,by rw[add_sub_cancel_left Q R];exact Ideal.mem_span_singleton.mp hR⟩
 rintro ⟨Q,hQ,h⟩
 exact⟨Q,hQ,P-Q,Ideal.mem_span_singleton.mpr h,add_sub_cancel Q P⟩
theorem aLi(D:Polynomial k)(hP:P∈af6 H l a w d n)
  (hd:n=0∨D.natDegree+n≤m):LC (cc D)*P∈af6 H l a w d m:=by
 obtain⟨Q,hQ,h⟩:=aKD.mp hP
 refine aKD.mpr ⟨_,aLk D hQ hd,?_⟩
 rw[←mul_sub (LC (cc D)) P Q]
 exact dvd_mul_of_dvd_right h _
theorem aKq(hn:n≤m):af6 H l a w d n≤af6 H l a w d m:=by
 intro P hP
 simpa only[map_one,one_mul] using aLi (m:=m) 1 hP (Or.inr (by simpa))
end aaa.aab
end
end
/- AsterBannerRetain71 -/
section
/-! The filtration at infinity using one cleared denominator, valid for every order even above the physical ceiling. -/
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv
local notation "Coord" => Fin 4
variable{F G H R:ahI k}{P Q S:ahJ k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
variable{A B:Polynomial k}
def ank(H:ahI k)(l a w d n r:ℕ):Submodule k (ahJ k) where
 carrier:={P | ∃A:Polynomial k,A≠0∧LC (cc A)*P∈af6 H l a w d (A.natDegree+n-r)}
 zero_mem':=⟨1,one_ne_zero,by rw[mul_zero];exact zero_mem _⟩
 add_mem':=by
  rintro P Q ⟨A,hA,hP⟩ ⟨B,hB,hQ⟩
  refine⟨A*B,mul_ne_zero hA hB,?_⟩
  rw[Polynomial.natDegree_mul hA hB,map_mul,map_mul,mul_add,
   mul_comm (LC (cc A)) (LC (cc B)),mul_assoc,mul_comm (LC (cc B)) (LC (cc A)),mul_assoc]
  exact Submodule.add_mem _ (aLi B hP (by omega)) (aLi A hQ (by omega))
 smul_mem':=by
  rintro c P ⟨A,hA,hP⟩
  refine⟨A,hA,?_⟩
  rw[mul_smul_comm c (LC (cc A)) P]
  exact Submodule.smul_mem _ _ hP
theorem aK9:aGB k l a w d n≤ank H l a w d n 0:=by
 intro P hP
 refine⟨1,one_ne_zero,?_⟩
 rw[map_one,map_one,one_mul,Polynomial.natDegree_one,zero_add,Nat.sub_zero]
 exact aKD.mpr ⟨P,hP,by rw[sub_self P];exact dvd_zero _⟩
theorem aLd(hs:s≤r):ank H l a w d n r≤ank H l a w d n s:=by
 rintro P ⟨A,hA,hP⟩
 exact⟨A,hA,aKq (by omega) hP⟩
theorem aLe(hp:LC H∣P):P∈ank H l a w d n r:=by
 refine⟨1,one_ne_zero,?_⟩
 rw[map_one,map_one,one_mul]
 exact aKD.mpr ⟨0,zero_mem _,by rw[sub_zero P];exact hp⟩
theorem aLg(hP:P∈ank H l a w d n r)(he:B.natDegree+n+s≤ m+r):
  LC (cc B)*P∈ank H l a w d m s:=by
 obtain⟨A,hA,h⟩:=hP
 refine⟨A,hA,?_⟩
 rw[mul_left_comm (LC (cc A)) (LC (cc B))]
 exact aLi B h (by omega)
theorem aLa(hB:B≠0)
  (hp:LC (cc B)*P∈ank H l a w d (n+B.natDegree) r):
  P∈ank H l a w d n r:=by
 obtain⟨A,hA,h⟩:=hp
 refine⟨A*B,mul_ne_zero hA hB,?_⟩
 rw[map_mul,map_mul,mul_assoc,Polynomial.natDegree_mul hA hB,
  show A.natDegree+B.natDegree+n=A.natDegree+(n+B.natDegree) by omega]
 exact h
end aaa.aab
end
end
/- AsterBannerLower71 -/
section
/-! The top physical coefficient of a polynomial scalar after a common degree shift. -/
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv
local notation "Coord" => Fin 4
variable{F G H R:ahI k}{P Q S:ahJ k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
variable{A:Polynomial k}
def lower(m:ℕ)(A:Polynomial k):=
 Polynomial.C (A.coeff m)*Polynomial.X^m-A
theorem aKR(ha:A.natDegree≤m)(hz:lower m A≠0):
  (lower m A).natDegree<m:=by
 have hb:(lower m A).natDegree≤ m:=by
  refine Polynomial.natDegree_sub_le _ _ |>.trans (max_le ?_ ha)
  exact(Polynomial.natDegree_C_mul_le ..).trans (Polynomial.natDegree_X_pow (R:=k) m).le
 refine lt_of_le_of_ne hb fun he=> ?_
 have hc:(lower m A).coeff m=0:=by
  rw[lower,Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow_self,
   mul_one,sub_self]
 apply Polynomial.leadingCoeff_ne_zero.mpr hz
 rw[←Polynomial.coeff_natDegree,he,hc]
theorem aKH(β:k)(P:ahJ k):
  β•P=LC (cc (Polynomial.C β))*P:=by
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro i
 rw[AddMonoidAlgebra.coeff_smul_apply,Polynomial.coeff_C_mul,aGd]
theorem aKS(A:Polynomial k)(m:ℕ)(P:ahJ k):
  LC (cc (Polynomial.X^m))*(A.coeff m•P) =
   LC (cc (lower m A))*P+LC (cc A)*P:=by
 rw[aKH,←mul_assoc,←add_mul,←map_add,←map_add,lower,sub_add_cancel,
  mul_comm (Polynomial.C _),map_mul,map_mul]
theorem aLc(ha:A.natDegree≤m)(hp:P∈ank H l a w d n r):
  LC (cc (lower m A))*P∈ank H l a w d (n+m) (r+1):=by
 by_cases hz:lower m A=0
 · rw[hz,map_zero,map_zero,zero_mul]
   exact zero_mem _
 have:=aKR ha hz
 exact aLg hp (by omega)
end aaa.aab
end
end
/- AsterBannerIndependent71 -/
section
/-! A relation over the fraction field would lower at least one physical leading coefficient. -/
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv
local notation "Coord" => Fin 4
variable{F G H R:ahI k}{P Q S:ahJ k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{ι:Type} [Fintype ι]{p₀:ι→ahJ k}
theorem aKQ(hP:∀i,p₀ i∈ank H l a w d n r)(A:ι→ Polynomial k)
  (hm:∀i,(A i).natDegree≤m)(hh:LC H∣ ∑i,LC (cc (A i))*p₀ i):
  ∑i,(A i).coeff m•p₀ i∈ank H l a w d n (r+1):=by
 apply aLa (pow_ne_zero m (Polynomial.X_ne_zero (R:=k)))
 rw[Polynomial.natDegree_X_pow,mul_sum]
 simp_rw [aKS]
 rw[sum_add_distrib]
 exact Submodule.add_mem _ (Submodule.sum_mem _ fun i _=>aLc (hm i) (hP i))
  (aLe hh)
theorem aLf(hP:∀i,p₀ i∈ank H l a w d n r)
  (hi:∀c:ι→k,∑i,c i•p₀ i∈ank H l a w d n (r+1)→ ∀i,c i=0)
  (A:ι→ Polynomial k)(hh:LC H∣ ∑i,LC (cc (A i))*p₀ i)(i:ι):A i=0:=by
 by_contra he
 let S:=Finset.univ.filter (fun j=>A j≠0)
 obtain⟨j,hj,hmax⟩:=exists_max_image S (fun j=>(A j).natDegree)
  ⟨i,mem_filter.mpr ⟨mem_univ _,he⟩⟩
 have hle (i:ι):(A i).natDegree≤(A j).natDegree:=by
  by_cases h:A i=0
  · rw[h,Polynomial.natDegree_zero]
    exact Nat.zero_le _
  exact hmax i (mem_filter.mpr ⟨mem_univ _,h⟩)
 apply Polynomial.leadingCoeff_ne_zero.mpr (mem_filter.mp hj).2
 rw[←Polynomial.coeff_natDegree]
 exact hi (fun i=>(A i).coeff (A j).natDegree) (aKQ hP A hle hh) j
variable{M:Type} [AddCommGroup M][Module E M]{z:ι→M}
theorem aLb(hP:∀i,p₀ i∈ank H l a w d n r)
  (hi:∀c:ι→k,∑i,c i•p₀ i∈ank H l a w d n (r+1)→ ∀i,c i=0)
  (hZ:∀A:ι→ Polynomial k,∑i,ν (A i)•z i=0→ LC H∣ ∑i,LC (cc (A i))*p₀ i):
  LinearIndependent E z:=by
 rw[Fintype.linearIndependent_iff]
 intro c hc i
 obtain⟨q,hq,A,hA⟩:=atR (E:=k) c
 have hh: ∑i,ν (A i)•z i=0:=by
  simp_rw [hA,mul_smul,←Finset.smul_sum,hc,smul_zero]
 have he:=aLf hP hi A (hZ A hh) i
 exact(mul_eq_zero.mp ((hA i).symm.trans (by rw[he,map_zero]))).resolve_left hq
end aaa.aab
end
end
/- AsterBannerGap71 -/
section
/-! Independent representatives for a single layer of an arbitrary pair of subspaces. -/
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable{M:Type} [AddCommGroup M][Module k M]
theorem gap(V W:Submodule k M)(hv:Module.Finite k V):
  ∃t:ℕ,finrank k V=t+finrank k (V⊓W:Submodule k M)∧ ∃z:Fin t→M,
   (∀i,z i∈V)∧(∀c:Fin t→k,∑i,c i•z i∈W→ ∀i,c i=0):=by
 let S:=V.map W.mkQ
 let B:=Module.finBasis k S
 have hm (i:Fin (finrank k S)):∃x∈V,W.mkQ x=(B i).val:=(B i).property
 choose z hz he using hm
 refine⟨finrank k S,(aJt V W).symm,z,hz,?_⟩
 have hi:LinearIndependent k (fun i=>W.mkQ (z i)):=by
  simp_rw [he]
  exact B.linearIndependent.map' S.subtype (LinearMap.ker_eq_bot.mpr S.subtype_injective)
 intro c hc
 have hh:W.mkQ (∑i,c i•z i)=0:=by
  rw[←LinearMap.mem_ker,Submodule.ker_mkQ]
  exact hc
 simp_rw [map_sum,map_smul] at hh
 exact Fintype.linearIndependent_iff.mp hi c hh
end aaa.aab
end
end
/- AsterBannerLayer71 -/
section
/-! Comparison of one quotient-height step with rational-function dimension. -/
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv
local notation "Coord" => Fin 4
variable{F G H R:ahI k}{P Q S:ahJ k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{M:Type} [AddCommGroup M][Module E M]{z:ahJ k→M}
 {V:Submodule k (ahJ k)}{aav:ℕ→ℕ}
def faithful(H:ahI k)(E:Type)[Field E][Algebra (Polynomial k) E]
  {M:Type} [AddCommGroup M][Module E M](z:ahJ k→M):=
 ∀(t:ℕ) (p:Fin t→ahJ k) (A:Fin t→ Polynomial k),
  ∑i,algebraMap (Polynomial k) E (A i)•z (p i)=0 →
   LC H∣ ∑i,LC (cc (A i))*p i
def axa(V:Submodule k (ahJ k))(H:ahI k)(l a w d n r:ℕ):=
 V⊓ank H l a w d n r
instance aKL [Module.Finite k V]:Module.Finite k (axa V H l a w d n r):=
 Submodule.finiteDimensional_of_le (K:=k) (V:=ahJ k)
  (inf_le_left:axa V H l a w d n r≤V)
theorem aKN(hv:V≤aGB k l a w d n):axa V H l a w d n 0=V:=
 inf_eq_left.mpr (hv.trans aK9)
theorem aKM[Module.Finite k V](hz:faithful H E z)(l a w d n r:ℕ):
  ∃t:ℕ,finrank k (axa V H l a w d n r)=t+finrank k (axa V H l a w d n (r+1)) ∧
   ∃p:Fin t→ahJ k,(∀i,p i∈axa V H l a w d n r) ∧
    LinearIndependent E (fun i=>z (p i)):=by
 obtain⟨t,ht,p,hp,hi⟩:=gap (M:=ahJ k) (k:=k) (axa V H l a w d n r)
  (ank H l a w d n (r+1)) aKL
 refine⟨t,?_,p,hp,aLb (p₀:=p) (fun i=>(hp i).2) hi (hz t p)⟩
 unfold axa at ht ⊢
 rw[inf_assoc,inf_eq_right.mpr (aLd (Nat.le_succ r))] at ht
 exact ht
theorem aKO(hv:V≤aGB k l a w d n)
  (hh:∀P∈axa V H l a w d n r,LC H∣P):
  finrank k (axa V H l a w d n r)≤(l+1)*aFJ (a-H.totalDegree)
   (w-Raw.index H) (w-Raw.index H) d (n-Raw.altitude d H):=by
 have he:axa V H l a w d n r≤ahN l (auB H a w d n):=by
  intro P hP
  obtain⟨hd,hf⟩:=ag5.mp (hv hP.1)
  have ht:=(Polynomial.C_dvd_iff_dvd_coeff H P).mp (hh P hP)
  exact ag5.mpr ⟨hd,fun i=>aKw (hf i) (ht i)⟩
 refine(Submodule.finrank_mono (R:=k) (M:=ahJ k) he).trans ?_
 rw[ahO]
 exact Nat.mul_le_mul_left _ (aKT ..)
end aaa.aab
end
end
/- AsterBannerBill71 -/
section
/-! Summing rational ranks independently of any height denominators. -/
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv
local notation "Coord" => Fin 4
variable{F G H R:ahI k}{P Q S:ahJ k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{M:Type} [AddCommGroup M][Module E M]{z:ahJ k→M}
 {V:Submodule k (ahJ k)}{aav:ℕ→ℕ}
def aKI(E:Type)[Field E]{M:Type} [AddCommGroup M][Module E M]
  (z:ahJ k→M)(V:Submodule k (ahJ k))(c:ℕ):=
 ∀t:ℕ,∀p:Fin t→ahJ k,(∀i,p i∈V)→ LinearIndependent E (fun i=>z (p i))→t≤c
theorem aKJ[Module.Finite k V](hz:faithful H E z)
  (hh:∀r< m,aKI E z (axa V H l a w d n r) (aav r)):
  finrank k (axa V H l a w d n 0)≤(∑r∈range m,aav r)+finrank k (axa V H l a w d n m):=by
 induction m with
 | zero=>rw[sum_range_zero,zero_add]
 | succ m ih=>
  obtain⟨t,ht,p,hp,hi⟩:=aKM (V:=V) hz l a w d n m
  have h₁:=hh m (Nat.lt_succ_self m) t p hp hi
  have h₂:=ih (fun r hr=>hh r (Nat.lt_succ_of_lt hr))
  rw[sum_range_succ]
  omega
theorem aKK[Module.Finite k V](hz:faithful H E z)
  (hv:V≤aGB k l a w d n)
  (hh:∀r< m,aKI E z (axa V H l a w d n r) (aav r))
  (he:∀P∈axa V H l a w d n m,LC H∣P)(hg: ∑r∈range m,aav r≤(l+1)*c):
  finrank k V≤(l+1)*c+(l+1)*aFJ (a-H.totalDegree) (w-Raw.index H)
   (w-Raw.index H) d (n-Raw.altitude d H):=by
 have hb:=aKJ hz hh
 rw[aKN hv] at hb
 exact hb.trans (Nat.add_le_add hg (aKO hv he))
end aaa.aab
end
end
/- AsterBannerSlices71 -/
section
/-! A second filtration by the last two jet variables. Thresholds may be nonmonotone. -/
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable{E M:Type} [Field E][AddCommGroup M][Module E M]
 {U V W:Submodule E M}{cap:ℕ→ Submodule E M}{μ bdr:ℕ→ℕ}
theorem aLm(h:V≤W)(U:Submodule E M)(hw:Module.Finite E W)
  (hg:finrank E W=finrank E V+n):
  finrank E (U⊓W:Submodule E M)≤finrank E (U⊓V:Submodule E M)+n:=by
 have h₁:Module.Finite E (U⊓W:Submodule E M):=
  Submodule.finiteDimensional_of_le (inf_le_right:U⊓W≤W)
 have h₂:Module.Finite E V:=Submodule.finiteDimensional_of_le h
 have hh:=Submodule.finrank_sup_add_finrank_inf_eq (U⊓W) V
 rw[inf_assoc,inf_eq_right.mpr h] at hh
 have hh':=Submodule.finrank_mono (sup_le (inf_le_right:U⊓W≤W) h)
 omega
theorem aLl(h₀:cap 0=⊥)(hc:Monotone cap)
  (hf:∀t,Module.Finite E (cap t))(hm:∀t≤w,finrank E (cap (t+1))=finrank E (cap t)+μ t)
  (hr:∀t≤w,bdr t≤r→Disjoint U (cap (t+1))):
  finrank E (U⊓cap (w+1):Submodule E M) ≤
   ∑t∈range (w+1),if r<bdr t then μ t else 0:=by
 have hh (n:ℕ) (hn:n≤w+1):
   finrank E (U⊓cap n:Submodule E M)≤ ∑t∈range n,if r<bdr t then μ t else 0:=by
  induction n with
  | zero=>rw[h₀,inf_bot_eq,finrank_bot,sum_range_zero]
  | succ n ih=>
   rw[sum_range_succ]
   split
   · exact(aLm (hc (Nat.le_succ n)) U (hf _) (hm n (by omega))).trans
      (Nat.add_le_add_right (ih (by omega)) _)
   rw[disjoint_iff.mp (hr n (by omega) (by omega)),finrank_bot]
   exact Nat.zero_le _
 exact hh _ le_rfl
def due(w:ℕ)(μ bdr:ℕ→ℕ)(r:ℕ):=
 ∑t∈range (w+1),if r<bdr t then μ t else 0
theorem aKu(w m:ℕ)(μ bdr:ℕ→ℕ):
  ∑r∈range m,due w μ bdr r≤ ∑t∈range (w+1),μ t*bdr t:=by
 unfold due
 rw[sum_comm]
 refine sum_le_sum fun t _=> ?_
 rw[←sum_filter,sum_const,smul_eq_mul,mul_comm]
 apply Nat.mul_le_mul_left
 apply le_trans _ (card_range (bdr t)).le
 exact card_le_card fun r hr=>mem_range.mpr (mem_filter.mp hr).2
end aaa.aab
end
end
/- AsterBannerFleet71 -/
section
/-! At each height, pass to the full rational span of the admissible labels. -/
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv
local notation "Coord" => Fin 4
variable{F G H R:ahI k}{P Q S:ahJ k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{M:Type} [AddCommGroup M][Module E M]{z:ahJ k→M}
 {V:Submodule k (ahJ k)}{aav:ℕ→ℕ}
variable{cap:ℕ→ Submodule E M}{μ bdr:ℕ→ℕ}
def aKz(E:Type)[Field E]{M:Type} [AddCommGroup M][Module E M]
  (z:ahJ k→M)(V:Submodule k (ahJ k)):=Submodule.span E (z '' (V:Set (ahJ k)))
theorem aKv(hP:P∈V):z P∈aKz E z V:=Submodule.subset_span ⟨P,hP,rfl⟩
theorem aLn(hs:s≤r):aKz E z (axa V H l a w d n r)≤aKz E z (axa V H l a w d n s):=
 Submodule.span_mono (Set.image_mono fun _ h=>⟨h.1,aLd hs h.2⟩)
theorem aKA(hc:∀P∈V,z P∈cap (w+1))(H:ahI k)(l a d n r:ℕ):
  aKz E z (axa V H l a w d n r)≤cap (w+1):=by
 apply Submodule.span_le.mpr
 rintro _ ⟨P,hP,rfl⟩
 exact hc P hP.1
theorem aLq(hz:faithful H E z)(he:z P=0):LC H∣P:=by
 have hx:=hz 1 (fun _=>P) (fun _=>1) (by simp[he])
 simpa using hx
theorem aKB(h₀:cap 0=⊥)(hc:Monotone cap)
  (hf:∀t,Module.Finite E (cap t))(hm:∀t≤w,finrank E (cap (t+1))=finrank E (cap t)+μ t)
  (hv:∀P∈V,z P∈cap (w+1))
  (hr:∀t≤w,Disjoint (aKz E z (axa V H l a w d n (bdr t))) (cap (t+1)))(r:ℕ):
  aKI E z (axa V H l a w d n r) (due w μ bdr r):=by
 intro t p hp hi
 let U:=aKz E z (axa V H l a w d n r)
 have he:=aKA hv H l a d n r
 have hU:Module.Finite E U:=by
  have:=hf (w+1)
  exact Submodule.finiteDimensional_of_le he
 have hx:Submodule.span E (Set.range fun i=>z (p i))≤U:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact aKv (hp i)
 have ht:=Submodule.finrank_mono hx
 rw[finrank_span_eq_card hi,Fintype.card_fin] at ht
 have hb:=aLl (U:=U) (bdr:=bdr) (r:=r) h₀ hc hf hm
  (fun i hi hs=>(hr i hi).mono_left (aLn hs))
 rw[inf_eq_left.mpr he] at hb
 exact ht.trans hb
end aaa.aab
end
end
/- AsterBannerSieve71 -/
section
/-! One last-two index must contain a nonzero class with the prescribed physical multiplicity. -/
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv
local notation "Coord" => Fin 4
variable{F G H R:ahI k}{P Q S:ahJ k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{M:Type} [AddCommGroup M][Module E M]{z:ahJ k→M}
 {V:Submodule k (ahJ k)}{aav:ℕ→ℕ}
variable{cap:ℕ→ Submodule E M}{μ bdr:ℕ→ℕ}
theorem sieve[Module.Finite k V](hz:faithful H E z)(hv:V≤aGB k l a w d n)
  (h₀:cap 0=⊥)(hc:Monotone cap)
  (hf:∀t,Module.Finite E (cap t))(hm:∀t≤w,finrank E (cap (t+1))=finrank E (cap t)+(l+1)*μ t)
  (hV:∀P∈V,z P∈cap (w+1))
  (hg: ∑t∈range (w+1),μ t*bdr t≤c)
  (hp:(l+1)*c+(l+1)*aFJ (a-H.totalDegree) (w-Raw.index H)
   (w-Raw.index H) d (n-Raw.altitude d H)<finrank k V):
  ∃t≤w,∃y∈aKz E z (axa V H l a w d n (bdr t)),y∈cap (t+1)∧y≠0:=by
 by_contra! hx
 have hr:∀t≤w,Disjoint (aKz E z (axa V H l a w d n (bdr t))) (cap (t+1)):=
  fun t ht=>Submodule.disjoint_def.mpr (hx t ht)
 have hs:∀P∈axa V H l a w d n (bdr w),LC H∣P:=
  fun P hP=>aLq hz (hx w le_rfl _ (aKv hP) (hV P hP.1))
 have hh: ∑r∈range (bdr w),due w (fun t=>(l+1)*μ t) bdr r≤(l+1)*c:=by
  apply(aKu ..).trans
  simp_rw [Nat.mul_assoc]
  rw[←mul_sum]
  exact Nat.mul_le_mul_left _ hg
 exact hp.not_ge (aKK hz hv (fun r _=>aKB h₀ hc hf hm hV hr r) hs hh)
end aaa.aab
end
end
/- AsterBannerTailBox71 -/
section
/-! The extra grading restricted to the second and third derivatives. -/
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv MvPolynomial aae abk.Geometry abk.agR
local notation "Coord" => Fin 4
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
def scale(i:Coord):=if 2≤ i.val then i.val else 0
def tail(x:Shape):=Finsupp.weight scale x
theorem aen(x:Shape):tail x=2*x 2+3*x 3:=by
 rw[tail,Finsupp.weight_eq_sum]
 simp[Fin.sum_univ_succ,smul_eq_mul,scale]
 omega
def width(F:MvPolynomial Coord E):=weightedTotalDegree scale F
theorem ahg(F:MvPolynomial Coord E):width F≤ idx F:=by
 refine agS.mpr fun x hx=> ?_
 have hh:ord x≤ idx F:=agZ Fin.val F _ hx
 change tail x≤_
 rw[aen]
 rw[ad8] at hh
 omega
def aha(a w r:ℕ):=(adI.entries a w w).filter (fun x=>tail x<r)
def ahb(E:Type)[Field E](a w r:ℕ):=
 restrictSupport E (↑(aha a w r):Set Shape)
theorem afA:x∈aha a w r↔x.degree≤a∧ord x≤w∧tail x<r:=by
 rw[aha,mem_filter,entry,ad8]
 omega
theorem afC:F∈ahb E a w r↔ ∀x∈F.support,x∈aha a w r:=
 mem_restrictSupport_iff E
theorem ah2(a w:ℕ):Monotone (ahb E a w):=by
 intro r s hrs F hF
 refine afC.mpr fun x hx=> ?_
 obtain⟨hx,hh,ht⟩:=afA.mp (afC.mp hF x hx)
 exact afA.mpr ⟨hx,hh,ht.trans_le hrs⟩
theorem ah0(hn:F≠0):F∈ahb E a w r↔
  F.totalDegree≤a∧idx F≤w∧width F<r:=by
 rw[afC]
 constructor
 · intro h
   obtain⟨x,hx,hg⟩:=F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y=>Finsupp.weight scale y)
   refine⟨Finset.sup_le fun x hx=>(afA.mp (h x hx)).1,
    Finset.sup_le fun x hx=>(afA.mp (h x hx)).2.1,?_⟩
   rw[width,weightedTotalDegree,hg]
   exact(afA.mp (h x hx)).2.2
 rintro ⟨ha,hw,hr⟩ x hx
 exact afA.mpr ⟨(le_totalDegree hx).trans ha,(agZ Fin.val F _ hx).trans hw,
  (agZ scale F _ hx).trans_lt hr⟩
instance ahZ:Module.Finite E (ahb E a w r):=
 Module.Finite.of_basis (basisRestrictSupport E _)
theorem ah5(E:Type)[Field E](a w r:ℕ):
  finrank E (ahb E a w r)=(aha a w r).card:=by
 rw[ahb,finrank_eq_card_basis (basisRestrictSupport E _)]
 exact Fintype.card_coe _
end aaa.aab
end
end
/- AsterBannerTailLaw71 -/
section
/-! Principal kernel of the extra index filtration and its exact cost. -/
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv MvPolynomial aae abk.Geometry abk.agR
local notation "Coord" => Fin 4
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
def principal(φ:MvPolynomial Coord E →ₐ[E] L)(H:MvPolynomial Coord E):=
 ∀F,φ F=0↔H∣F
def ahT(H:MvPolynomial Coord E)(a w r:ℕ):=
 ahb E (a-H.totalDegree) (w-idx H) (r-width H)
def ahc(φ:MvPolynomial Coord E →ₐ[E] L)(a w r:ℕ):=
 (ahb E a w r).map φ.toLinearMap
instance ah6:Module.Finite E (ahc φ a w r):=by
 unfold ahc
 infer_instance
theorem ah3(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w):
  H*F∈ahb E a w r↔F∈ahT H a w r:=by
 by_cases he:F=0
 · rw[he,mul_zero]
   exact iff_of_true (zero_mem _) (zero_mem _)
 rw[ah0 (mul_ne_zero hh he),ahT,ah0 he,totalDegree_mul_of_isDomain hh he,
  idx,width,aia _ hh he,aia _ hh he]
 unfold idx width at *
 omega
theorem ah1(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)
  (r:ℕ):ahb E a w r⊓LinearMap.ker φ.toLinearMap =
   (ahT H a w r).map (LinearMap.mulLeft E H):=by
 ext F
 rw[Submodule.mem_inf,LinearMap.mem_ker]
 change F∈ahb E a w r∧φ F=0↔_
 rw[hp F]
 constructor
 · rintro ⟨hF,G,rfl⟩
   exact⟨G,(ah3 hh hb hu).mp hF,rfl⟩
 rintro ⟨G,hG,rfl⟩
 exact⟨(ah3 hh hb hu).mpr hG,dvd_mul_right _ G⟩
theorem ah4(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)
  (r:ℕ):finrank E (ahc φ a w r)+(aha (a-H.totalDegree) (w-idx H) (r-width H)).card =
   (aha a w r).card:=by
 have hx:Function.Injective (LinearMap.mulLeft E H):=fun _ _ he=>mul_left_cancel₀ hh he
 have hg:=(φ.toLinearMap.domRestrict (ahb E a w r)).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
  Submodule.map_comap_eq,Submodule.range_subtype,ah1 hp hh hb hu,ahM _ hx,
  ahT,ah5,ah5] at hg
 exact hg
end aaa.aab
end
end
end
end
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
section
/- AsterBannerTailRows71 -/
section
/-! Increment in the quotient, expressed by shifted rows of the two boxes. -/
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv MvPolynomial aae abk.Geometry abk.agR
local notation "Coord" => Fin 4
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
def row(a w q t:ℕ):=(adI.entries a w w).filter (fun x=>tail x+q=t)
theorem ahY(a w q t:ℕ):
  (aha a w (t+1-q)).card=(aha a w (t-q)).card+(row a w q t).card:=by
 have he:aha a w (t+1-q)=aha a w (t-q) ∪ row a w q t:=by
  ext x
  by_cases hx:x∈adI.entries a w w<;>simp[row,aha,hx]<;>omega
 rw[he,card_union_of_disjoint]
 rw[disjoint_left]
 intro x hx hx'
 have h₁:=(mem_filter.mp hx).2
 have h₂:=(mem_filter.mp hx').2
 omega
theorem ah8(φ:MvPolynomial Coord E →ₐ[E] L)(a w:ℕ):
  Monotone (ahc φ a w):=
 fun _ _ hrs=>Submodule.map_mono (ah2 a w hrs)
theorem ah9(φ:MvPolynomial Coord E →ₐ[E] L)(a w:ℕ):
  ahc φ a w 0=⊥ := by
 apply eq_bot_iff.mpr
 rintro _ ⟨F,hF,rfl⟩
 have hz:F=0:=by
  by_contra he
  exact Nat.not_lt_zero _ ((ah0 he).mp hF).2.2
 rw[hz,map_zero]
 exact zero_mem _
def increment(a w b u q t:ℕ):=(row a w 0 t).card-(row (a-b) (w-u) q t).card
theorem ah7(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(t:ℕ):
  finrank E (ahc φ a w (t+1))=finrank E (ahc φ a w t)+
   increment a w H.totalDegree (idx H) (width H) t ∧
  (row (a-H.totalDegree) (w-idx H) (width H) t).card≤(row a w 0 t).card:=by
 have hm:=Submodule.finrank_mono (ah8 φ a w (Nat.le_succ t))
 rw[Nat.succ_eq_add_one] at hm
 have h₁:=ah4 hp hh hb hu t
 have h₂:=ah4 hp hh hb hu (t+1)
 have he:=ahY a w 0 t
 rw[Nat.sub_zero,Nat.sub_zero] at he
 rw[ahY,he] at h₂
 unfold increment
 omega
def afq(φ:MvPolynomial Coord E →ₐ[E] L)(l a w t:ℕ):=
 ahN l (ahc φ a w t)
theorem ahW(φ:MvPolynomial Coord E →ₐ[E] L)(l a w:ℕ):
  Monotone (afq φ l a w):=fun _ _ ht=>afg le_rfl (ah8 φ a w ht)
theorem ahX(φ:MvPolynomial Coord E →ₐ[E] L)(l a w:ℕ):afq φ l a w 0=⊥ := by
 apply eq_bot_iff.mpr
 intro P hP
 rw[Submodule.mem_bot]
 rw[afq,ah9] at hP
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro i
 rw[Polynomial.coeff_zero]
 exact(ag5.mp hP).2 i
instance ahU:Module.Finite E (afq φ l a w t):=ahP
theorem ahV(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(l t:ℕ):
  finrank E (afq φ l a w (t+1))=finrank E (afq φ l a w t)+
   (l+1)*increment a w H.totalDegree (idx H) (width H) t:=by
 rw[afq,afq,ahO,ahO,(ah7 hp hh hb hu t).1,mul_add]
end aaa.aab
end
end
/- AsterBannerProjection71 -/
section
/-! Evaluate label coefficients on the function field of the prime hypersurface. -/
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv
local notation "Coord" => Fin 4
variable{F G H R:ahI k}{P Q S:ahJ k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open aae abk.Geometry abk.agR
variable{L:Type} [Field L][Algebra E L]{φ:MvPolynomial Coord E →ₐ[E] L}
def aLA(k:Type)[Field k]{E L:Type} [Field E][Field L][Algebra E L]
  [Algebra (Polynomial k) E](φ:MvPolynomial Coord E →ₐ[E] L):ahI k →+* L:=
 φ.toRingHom.comp (MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E))
def project(k:Type)[Field k]{E L:Type} [Field E][Field L][Algebra E L]
  [Algebra (Polynomial k) E](φ:MvPolynomial Coord E →ₐ[E] L):ahJ k →+* Polynomial L:=
 Polynomial.mapRingHom (aLA k φ)
theorem ahR(P:ahJ k)(φ:MvPolynomial Coord E →ₐ[E] L)(i:ℕ):
  (project k φ P).coeff i=φ (toE (P.coeff i)):=Polynomial.coeff_map (p:=P) (aLA k φ) i
theorem aGV(hp:principal φ (toE H))(hh:Raw.Atom R H):
  project k φ P=0↔LC H∣P:=by
 rw[Polynomial.C_dvd_iff_dvd_coeff]
 constructor
 · intro he i
   rw[←Raw.aEQ (E:=E) hh.prime hh.degree_pos,←hp,←ahR,he,Polynomial.coeff_zero]
 intro he
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro i
 rw[ahR,Polynomial.coeff_zero,hp,Raw.aEQ hh.prime hh.degree_pos]
 exact he i
theorem aL5(φ:MvPolynomial Coord E →ₐ[E] L)(A:Polynomial k):
  project k φ (LC (cc A))=algebraMap E (Polynomial L) (ν A):=by
 change (LC (cc A)).map (aLA k φ)=_
 rw[Polynomial.map_C,aLA,RingHom.comp_apply,MvPolynomial.map_C]
 exact congrArg Polynomial.C (φ.commutes (ν A))
theorem ajw(hp:principal φ (toE H))(hh:Raw.Atom R H):
  faithful H E (project k φ):=by
 intro t p A h
 rw[←aGV hp hh,map_sum]
 refine Eq.trans (sum_congr rfl fun i _=> ?_) h
 rw[map_mul,aL5,Algebra.smul_def]
theorem ahQ(φ:MvPolynomial Coord E →ₐ[E] L)(hP:P∈ahS k l a w):
  project k φ P∈afq φ l a w (w+1):=by
 obtain⟨hd,hf⟩:=ahL.mp hP
 refine ag5.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i=> ?_⟩
 rw[ahR]
 refine⟨toE (P.coeff i),?_,rfl⟩
 apply afC.mpr
 intro x hx
 rw[Raw.ahK] at hx
 obtain⟨ha,hw,_⟩:=entry.mp (mem_box.mp (hf i) _ hx)
 exact afA.mpr ⟨ha,hw,by rw[aen];rw[ad8] at hw;omega⟩
end aaa.aab
end
end
/- AsterBannerInterpolate71 -/
section
/-! The complete dimension comparison for grid and translated-pole interpolation. -/
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv
local notation "Coord" => Fin 4
variable{F G H R:ahI k}{P Q S:ahJ k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open aae abk.Geometry abk.agR
variable{L:Type} [Field L][Algebra E L]{φ:MvPolynomial Coord E →ₐ[E] L}
variable{ι:Type}{pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
open Raw
variable{bdr:ℕ→ℕ}
def ajy(φ:MvPolynomial Coord E →ₐ[E] L)(pin msg:ι→k)(μ:ι→ℕ)
  (H:ahI k)(D:Polynomial k)(π:ahJ k →ₗ[k] ahJ k)
  (l a w d n r:ℕ):=
 aKz E (project k φ) (axa (aKo pin msg μ H D π l a w d n) H l a w d n r)
structure aji(b u L h l a w m e δ c:ℕ):Prop where
 ajs:aKn b u a w m e δ
 aaS:w≤a
 small:w-u≤a-b
 aaR:a≤l
 whole:L+131071*(a-b)≤ajr (131071+h) L m e
 extra:aDc l a w b u (ajr (131071+h) L m e) h δ c <
  amv l a w b u (ajr (131071+h) L m e) L h
variable[Fintype ι][CharP k 2130706433]
theorem interpolate(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (hp:∀P∈ahS k l a w,π P∈ahS k l a w)
  (hf:∀i,ajj (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hφ:principal φ (toE H))
  (hM:aji H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
   D.natDegree l a w m e δ c)
  (ht: ∑t∈range (w+1),
   increment a w H.totalDegree (Raw.index H) (width (toE H)) t*bdr t≤c):
  ∃t≤w,∃y∈ajy φ pin msg (fun i=>m-e*μ i) H D π l a w
   (131071+D.natDegree)
   (ajr (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
   (bdr t),y∈afq φ l a w (t+1)∧y≠0:=by
 have h₁:=ajm hh hD hM.aaS hM.small hM.aaR hp hf hc hM.ajs hM.whole hM.extra
 have hr (t:ℕ):=ahV hφ (ajp hh.prime.ne_zero)
  ((ajn _).le.trans hM.ajs.size) ((ajo _).le.trans hM.ajs.width) l t
 simp_rw [ajn,ajo] at hr
 exact sieve (ajw hφ hh) ajl (ahX φ l a w) (ahW φ l a w)
  (fun _=>ahU) (fun t _=>hr t)
  (fun P hP=>ahQ φ (ajv (ajl hP))) ht h₁
end aaa.aab
end
end
/- AsterBannerAt71 -/
section
/-! An evaluated label coefficient inherits physical height, all grid contacts, and its rationally reduced height. -/
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv
local notation "Coord" => Fin 4
variable{F G H R:ahI k}{P Q S:ahJ k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
variable{ι:Type}{pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
 {π:ahJ k →ₗ[k] ahJ k}
variable{V:Submodule k (ahI k)}
theorem aLU(z:k)(i j:ℕ):aHC z i (LV^j)=
  cc (Polynomial.C ((Polynomial.taylor z (Polynomial.X^j)).coeff i)):=by
 let g:k →+* ahI k:=(cc).comp Polynomial.C
 have h:=Polynomial.coeff_map (p:=Polynomial.taylor z (Polynomial.X^j)) g i
 rw[Polynomial.map_taylor,Polynomial.map_pow,Polynomial.map_X] at h
 exact h
theorem aLS(hp:P∈ahN l V)(z:k)(i:ℕ):aHC z i P∈V:=by
 obtain⟨hd,hf⟩:=ag5.mp hp
 rw[P.as_sum_range_C_mul_X_pow,map_sum]
 refine Submodule.sum_mem _ fun j _=> ?_
 rw[aIj,aLU,mul_comm,←aGd]
 exact Submodule.smul_mem _ _ (hf j)
theorem aLR(hp:P∈ank H l a w d n r)(z:k)(i:ℕ):
  ∃A:Polynomial k,A≠0∧ ∃G∈awu k a w w d (A.natDegree+n-r),
   H∣cc A*aHC z i P-G:=by
 obtain⟨A,hA,h₁⟩:=hp
 obtain⟨Q,hQ,F,hF⟩:=aKD.mp h₁
 have he:=congrArg (aHC z i) hF
 rw[map_sub,aIj,aIj] at he
 exact⟨A,hA,_,aLS hQ z i,_,he⟩
theorem aLQ(hp:P∈aKo pin msg μ H D π l a w d n)(z:k)(i:ℕ):
  aKr pin msg μ H (aHC z i P):=
 (aKF.mp (aLS (aKC.mp hp).1 z i)).2
theorem aLT{T:Type} [CommRing T]{φ:ahI k →+* T}
  {A:ajz k}{g₀:Polynomial k}{z:k}
  (hr:A.residue D z g₀)(ht:φ (cc D)∣φ (xx 0)-φ (cc g₀))
  (hp:P∈aKo pin msg μ H D (A.swap l) l a w d n)(i:ℕ):
  ∃G,φ (cc D)^(a-i)∣φ (cc (A.determinant^l)*aHC z i P-H*G):=by
 obtain⟨Q,hQ,hc⟩:=(aKC.mp hp).2
 exact ajz.pull hr ht (ajv (ajl hp)) (ahL.mp hQ).1 hc i
end aaa.aab
end
end
/- AsterSprigBound71 -/
section
/-! Signed degree bounds permit a negative offset after dividing by the hit locator. -/
noncomputable section
namespace aaa.aeV
open adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
def Under(L:ℤ)(A:Polynomial k):=A≠0→(A.natDegree:ℤ)≤L
namespace Under
theorem zero(L:ℤ):Under L (0:Polynomial k):=fun h=>(h rfl).elim
theorem mono(hA:Under L A)(hh:L≤M):Under M A:=fun hn=>(hA hn).trans hh
theorem add(hA:Under L A)(hB:Under L B):Under L (A+B):=by
 by_cases ha:A=0
 · rwa[ha,zero_add]
 by_cases hb:B=0
 · rwa[hb,add_zero]
 intro _
 have hh:=Polynomial.natDegree_add_le A B
 have:=hA ha
 have:=hB hb
 omega
theorem neg(hA:Under L A):Under L (-A):=by
 intro hn
 rw[Polynomial.natDegree_neg]
 exact hA (neg_ne_zero.mp hn)
theorem mul(hA:Under L A)(hB:Under M B):Under (L+M) (A*B):=by
 intro hn
 obtain⟨ha,hb⟩:=mul_ne_zero_iff.mp hn
 rw[Polynomial.natDegree_mul ha hb,Nat.cast_add]
 exact add_le_add (hA ha) (hB hb)
theorem cancel(ha:A≠0)(h:Under L (A*B)):Under (L-A.natDegree) B:=by
 intro hb
 have he:=h (mul_ne_zero ha hb)
 rw[Polynomial.natDegree_mul ha hb] at he
 omega
theorem sum{ι:Type}{s:Finset ι}{f:ι→ Polynomial k}
  (hh:∀i∈s,Under L (f i)):Under L (∑i∈s,f i):=by
 induction s using Finset.cons_induction with
 | empty=>rw[sum_empty];exact zero _
 | cons i s hi ih=>
  rw[sum_cons]
  simp only[forall_mem_cons] at hh
  exact hh.1.add (ih hh.2)
end Under
def Slope(g:ℕ)(L:ℤ)(F:ahI k):=
 ∀x:Shape,Under (L+g*(x.degree:ℤ)) (F.coeff x)
theorem aMi:Slope g h F↔aJd g h F:=by
 constructor
 · intro he x
   by_cases hx:F.coeff x=0
   · rw[hx,Polynomial.natDegree_zero];exact Nat.zero_le _
   exact_mod_cast he x hx
 intro he x _
 exact_mod_cast he x
namespace Slope
theorem mono(hf:Slope g L F)(hh:L≤M):Slope g M F:=
 fun x=>(hf x).mono (add_le_add_left hh _)
theorem add(hf:Slope g L F)(ht:Slope g L G):Slope g L (F+G):=by
 intro x
 rw[AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
 exact(hf x).add (ht x)
theorem neg(hf:Slope g L F):Slope g L (-F):=by
 intro x
 rw[MvPolynomial.coeff_neg]
 exact(hf x).neg
theorem mul(hf:Slope g L F)(ht:Slope g M G):Slope g (L+M) (F*G):=by
 intro x
 rw[MvPolynomial.coeff_mul]
 apply Under.sum
 rintro ⟨i,j⟩ hij
 have he:i+j=x:=mem_antidiagonal.mp hij
 subst x
 rw[map_add,Nat.cast_add,mul_add]
 exact((hf i).mul (ht j)).mono (by omega)
theorem cancel(ha:A≠0)(hf:Slope g L (cc A*F)):
  Slope g (L-A.natDegree) F:=by
 intro x
 have hx:=hf x
 rw[MvPolynomial.coeff_C_mul] at hx
 exact(Under.cancel ha hx).mono (by omega)
theorem zero(g:ℕ)(L:ℤ):Slope g L (0:ahI k):=by
 intro x
 rw[MvPolynomial.coeff_zero]
 exact Under.zero _
end Slope
end aaa.aeV
end
end
/- AsterSprigCorrection71 -/
section
/-! Finite polynomial correction for an implicit equation with normalized linear term. -/
noncomputable section
namespace aaa.aeV
open adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
def aLr(n:ℕ)(F:ahI k):=F∈idealOfVars Coord (Polynomial k)^n
theorem aLF:aLr n F↔ ∀x:Shape,x.degree<n→F.coeff x=0:=
 mem_pow_idealOfVars_iff' ..
theorem aLG:aLr 1 F↔constantCoeff F=0:=by
 rw[aLF]
 constructor
 · intro he
   exact he 0 (by simp)
 intro he x hx
 have hz:x=0:=(Finsupp.degree_eq_zero_iff x).mp (by omega)
 subst x
 exact he
theorem aLr.mul(hF:aLr m F)(hG:aLr n G):aLr (m+n) (F*G):=by
 rw[aLr,pow_add]
 exact Ideal.mul_mem_mul hF hG
theorem aLr.right(hF:aLr n F)(G:ahI k):aLr n (F*G):=
 Ideal.mul_mem_right _ _ hF
theorem aLr.left(hF:aLr n F)(G:ahI k):aLr n (G*F):=
 Ideal.mul_mem_left _ _ hF
theorem aLr.cc(hF:aLr n F)(hn:0<n):constantCoeff F=0:=
 aLF.mp hF 0 (by simpa)
theorem Slope.sub(hF:Slope g L F)(hG:Slope g L G):Slope g L (F-G):=by
 rw[sub_eq_add_neg]
 exact hF.add hG.neg
theorem Slope.aL6(hF:Slope g (-L) F)(hG:Slope g 0 G)
  (hH:Slope g L H)(hQ:Slope g (-L) Q):
  Slope g (-L) (F+G*Q+H*Q^2):=by
 rw[sq,←mul_assoc]
 refine(hF.add ((hG.mul hQ).mono (by omega))).add ?_
 exact((hH.mul hQ).mul hQ).mono (by omega)
theorem aLB(hf:constantCoeff F=0)(hg:constantCoeff G=1)
  (hF:Slope g (-L) F)(hG:Slope g 0 G)(hH:Slope g L H)(n:ℕ):
  ∃Q:ahI k,constantCoeff Q=0∧Slope g (-L) Q∧aLr (n+1) (F+G*Q+H*Q^2):=by
 induction n with
 | zero=>
  refine⟨0,map_zero _,Slope.zero _ _,aLG.mpr ?_⟩
  simp[hf]
 | succ n ih=>
  obtain⟨Q,hq,hQ,h⟩:=ih
  let V:=F+G*Q+H*Q^2
  have hv:constantCoeff V=0:=h.cc (Nat.succ_pos _)
  refine⟨Q-V,by rw[map_sub,hq,hv,sub_zero],hQ.sub (hF.aL6 hG hH hQ),?_⟩
  have hx:aLr 1 (1-G-2*H*Q+H*V):=by
   rw[aLG]
   simp[hq,hg,hv]
  have he:F+G*(Q-V)+H*(Q-V)^2=V*(1-G-2*H*Q+H*V):=by unfold V;ring
  rw[he]
  exact h.mul hx
end aaa.aeV
end
end
/- AsterSprigDial71 -/
section
/-! Scale the perturbation parameters by a power of the normalized separant. -/
noncomputable section
namespace aaa.aeV
open adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
def aLJ(A:Polynomial k):ahI k →ₐ[Polynomial k] ahI k:=
 aeval fun i:Coord=>cc A*xx i
theorem aLO(A:Polynomial k)(i:Coord):aLJ A (xx i)=cc A*xx i:=aeval_X ..
theorem aLL(A:Polynomial k)(x:Shape)(P:Polynomial k):
  aLJ A (monomial x P)=monomial x (A^x.degree*P):=by
 rw[←C_mul_monomial,monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,
  algHom_C,algebraMap_eq,map_prod]
 simp_rw [map_pow (aLJ A),aLO,mul_pow]
 rw[prod_mul_distrib,Finset.prod_pow_eq_pow_sum,map_pow,adW]
 rw[show ∑i,x i=x 0+x 1+x 2+x 3 by simp[Fin.sum_univ_succ,add_assoc]]
 ring
theorem aLK(A:Polynomial k)(F:ahI k)(x:Shape):
  (aLJ A F).coeff x=A^x.degree*F.coeff x:=by
 conv=>lhs;rw[F.as_sum,map_sum,MvPolynomial.coeff_sum]
 simp_rw [aLL,MvPolynomial.coeff_monomial]
 rw[Finset.sum_ite_eq']
 split
 · rfl
 next h=>rw[notMem_support_iff.mp h,mul_zero]
def aMd(A:Polynomial k)(e c:ℕ)(F:ahI k):=
 ∑x∈F.support,monomial x (A^(e*x.degree-c)*F.coeff x)
theorem aMe(A:Polynomial k)(e c:ℕ)(F:ahI k)(x:Shape):
  (aMd A e c F).coeff x=A^(e*x.degree-c)*F.coeff x:=by
 rw[aMd,MvPolynomial.coeff_sum]
 simp_rw [MvPolynomial.coeff_monomial]
 rw[Finset.sum_ite_eq']
 split
 · rfl
 next h=>rw[notMem_support_iff.mp h,mul_zero]
theorem aMg(A:Polynomial k)(e c:ℕ)(F:ahI k):
  constantCoeff (aMd A e c F)=constantCoeff F:=by
 change (aMd A e c F).coeff 0=F.coeff 0
 rw[aMe,map_zero,mul_zero,Nat.zero_sub,pow_zero,one_mul]
theorem aLI(hc:c≤e)(hf:c=0∨constantCoeff F=0)(hx:F.coeff x≠0):
  c≤e*x.degree:=by
 rcases hf with rfl|hf
 · exact Nat.zero_le _
 have hh:x.degree≠0:=fun he=>hx (by rw[(Finsupp.degree_eq_zero_iff x).mp he];exact hf)
 exact hc.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hh))
theorem aMf(A:Polynomial k)(hc:c≤e)(hf:c=0∨constantCoeff F=0):
  aLJ (A^e) F=cc (A^c)*aMd A e c F:=by
 ext x:1
 rw[aLK,MvPolynomial.coeff_C_mul,aMe,←pow_mul,←mul_assoc,←pow_add]
 by_cases hx:F.coeff x=0
 · rw[hx,mul_zero,mul_zero]
 rw[Nat.add_sub_of_le (aLI hc hf hx)]
end aaa.aeV
end
end
/- AsterSprigRate71 -/
section
/-! The normalization saves exactly one separant on the linear term and e on the constant term. -/
noncomputable section
namespace aaa.aeV
open adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}
theorem aMh(hA:A.natDegree≤δ)(hF:Slope g L F)
  (hc:c≤e)(hf:c=0∨constantCoeff F=0):
  Slope (g+e*δ) (L-(c:ℤ)*δ) (aMd A e c F):=by
 intro x hx
 rw[aMe] at hx ⊢
 obtain⟨h₁,h₂⟩:=mul_ne_zero_iff.mp hx
 rw[Polynomial.natDegree_mul h₁ h₂,Polynomial.natDegree_pow,Nat.cast_add]
 have h₃:=Nat.mul_le_mul_left (e*x.degree-c) hA
 have h₄:=aLI hc hf h₂
 refine(add_le_add (Int.ofNat_le.mpr h₃) (hF x h₂)).trans ?_
 simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_sub h₄]
 apply le_of_eq
 ring
theorem aLM(hA:A.natDegree≤δ)(hF:Slope g L F)(e:ℕ):
  Slope (g+e*δ) L (aLJ (A^e) F):=by
 rw[aMf A (Nat.zero_le e) (Or.inl rfl),pow_zero,map_one,one_mul]
 simpa using aMh hA hF (Nat.zero_le e) (Or.inl rfl)
theorem aL2(hF:Slope g δ F):(constantCoeff F).natDegree≤δ:=by
 exact(aMi.mp hF 0).trans (by simp)
theorem aL1(hG:Slope g δ G)(he:1≤e):
  ∃R:ahI k,constantCoeff R=1∧Slope (g+e*δ) 0 R ∧
   aLJ (constantCoeff G^e) G=cc (constantCoeff G)*R:=by
 let A:=constantCoeff G
 have hA:=aL2 hG
 have hc:Slope g δ (cc A):=aMi.mpr (aJd.const hA g)
 have h₀:constantCoeff (G-cc A)=0:=by simp[A]
 let T:=aMd A e 1 (G-cc A)
 refine⟨1+T,?_,?_,?_⟩
 · rw[map_add,map_one,show constantCoeff T=_ from aMg ..,h₀,add_zero]
 · have h₁:Slope (g+e*δ) 0 (1:ahI k):=by
    simpa using aMi.mpr (aJd.num (k:=k) (g+e*δ) 1)
   have h₂:=aMh hA (hG.sub hc) he (Or.inr h₀)
   exact h₁.add (by simpa[T,A] using h₂)
 have hx:=aMf A he (Or.inr h₀)
 rw[map_sub,algHom_C,algebraMap_eq,pow_one] at hx
 rw[mul_add,mul_one,add_comm]
 exact sub_eq_iff_eq_add.mp hx
end aaa.aeV
end
end
/- AsterSprigSolve71 -/
section
/-! Solve the scaled equation to arbitrary finite order at the full linear or quadratic rate. -/
noncomputable section
namespace aaa.aeV
open adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}
theorem aMk(F G H Q:ahI k)(A:Polynomial k)(he:e=0∧H=0∨e=1):
  cc (A^(e+1))*F+(cc A*G)*(cc (A^e)*Q)+H*(cc (A^e)*Q)^2 =
   cc (A^(e+1))*(F+G*Q+H*Q^2):=by
 rcases he with ⟨rfl,rfl⟩|rfl
 · simp;ring
 rw[map_pow,map_pow]
 ring
theorem aMj(hF:Slope g ((δ:ℤ)-γ) F)(hf:constantCoeff F=0)
  (hG:Slope g δ G)(hH:Slope g ((γ:ℤ)+e*δ) H)
  (he:e=0∧H=0∨e=1)(hA:A=constantCoeff G)(n:ℕ):
  ∃Q:ahI k,constantCoeff Q=0∧Slope (g+(e+1)*δ) (-(γ:ℤ)) Q ∧
   aLr (n+1) (aLJ (A^(e+1)) F+aLJ (A^(e+1)) G*Q+aLJ (A^(e+1)) H*Q^2):=by
 have ha:A.natDegree≤δ:=hA.symm ▸ aL2 hG
 let L':ℤ:=γ+e*δ
 let U:=aMd A (e+1) (e+1) F
 have hu:constantCoeff U=0:=(aMg ..).trans hf
 have hU:Slope (g+(e+1)*δ) (-L') U:=by
  have hx:=aMh ha hF (le_rfl:e+1≤e+1) (Or.inr hf)
  apply hx.mono
  unfold L'
  push_cast
  linarith
 obtain⟨V,hv,hV,hy⟩:=aL1 hG (show 1≤e+1 by omega)
 rw[←hA] at hy
 obtain⟨Q,hq,hQ,h⟩:=aLB hu hv hU hV (aLM ha hH (e+1)) n
 refine⟨cc (A^e)*Q,by rw[map_mul,hq,mul_zero],?_,?_⟩
 · have hb:(A^e).natDegree≤e*δ:=by
    rw[Polynomial.natDegree_pow]
    exact Nat.mul_le_mul_left _ ha
   have hz:=aMi.mpr (aJd.const hb (g+(e+1)*δ))
   refine(hz.mul hQ).mono ?_
   unfold L'
   push_cast
   linarith
 have hh:e=0∧aLJ (A^(e+1)) H=0∨e=1:=by
  rcases he with ⟨he,hz⟩|he
  · exact Or.inl ⟨he,by rw[hz,map_zero]⟩
  exact Or.inr he
 rw[aMf A (le_rfl:e+1≤e+1) (Or.inr hf),hy,aMk _ _ _ _ _ hh]
 exact h.left _
theorem solve(hF:Slope g ((δ:ℤ)-γ) F)(hf:constantCoeff F=0)
  (hG:Slope g δ G)(hH:Slope g ((γ:ℤ)+δ) H)
  (he:e=1∧H=0∨e=2)(hA:A=constantCoeff G)(n:ℕ):
  ∃Q:ahI k,constantCoeff Q=0∧Slope (g+e*δ) (-(γ:ℤ)) Q ∧
   aLr (n+1) (aLJ (A^e) F+aLJ (A^e) G*Q+aLJ (A^e) H*Q^2):=by
 rcases he with ⟨rfl,rfl⟩|rfl
 · exact aMj (e:=0) hF hf hG (Slope.zero _ _) (Or.inl ⟨rfl,rfl⟩) hA n
 exact aMj (e:=1) hF hf hG (by simpa using hH) (Or.inr rfl) hA n
end aaa.aeV
end
end
/- AsterSprigTaylor71 -/
section
/-! An exact second-order Taylor identity in the highest derivative. Twice the expression avoids divisions. -/
noncomputable section
namespace aaa.aeV
open adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
def raise(v:Coord→ahI k)(F:ahI k):Coord→ahI k:=
 ![v 0,v 1,v 2,v 3+F]
def aLs(x:Shape)(P:Polynomial k):=
 cc P*xx 0^x 0*xx 1^x 1*xx 2^x 2
theorem aLt(x:Shape)(P:Polynomial k):pderiv 3 (aLs x P)=0:=by
 simp[aLs,pderiv_X]
theorem aLu(x:Shape)(P:Polynomial k)(v:Coord→ahI k)(F:ahI k):
  aeval (raise v F) (aLs x P)=aeval v (aLs x P):=by
 simp[aLs,raise]
theorem aMm(hF:pderiv 3 F=0)
  (v:Coord→ahI k)(Q:ahI k)(hf:aeval (raise v Q) F=aeval v F)
  (hi:i≤2):
  2*aeval (raise v Q) (F*xx 3^i)=2*aeval v (F*xx 3^i)+
   (2*aeval v (pderiv 3 (F*xx 3^i)))*Q+
   aeval v (pderiv 3 (pderiv 3 (F*xx 3^i)))*Q^2:=by
 simp[raise] at hf
 interval_cases i<;>simp[sq,hF,raise,hf]<;>ring
theorem aLX(x:Shape)(P:Polynomial k)(v:Coord→ahI k)(Q:ahI k)
  (hi:x 3≤2):
  2*aeval (raise v Q) (monomial x P)=2*aeval v (monomial x P)+
   (2*aeval v (pderiv 3 (monomial x P)))*Q+
   aeval v (pderiv 3 (pderiv 3 (monomial x P)))*Q^2:=by
 rw[aGq]
 exact aMm (aLt x P) v Q (aLu x P v Q) hi
theorem aAY(hh:Raw.index H≤8)(v:Coord→ahI k)(Q:ahI k):
  2*aeval (raise v Q) H=2*aeval v H+
   (2*aeval v (pderiv 3 H))*Q+
   aeval v (pderiv 3 (pderiv 3 H))*Q^2:=by
 rw[H.as_sum]
 simp only[map_sum,mul_sum,sum_mul,←sum_add_distrib]
 refine sum_congr rfl fun x hx=>aLX x _ v Q ?_
 have h₀:ord x ≤8:=(Finset.le_sup (f:=Finsupp.weight Fin.val) hx).trans hh
 rw[ad8] at h₀
 omega
theorem aMc(hh:Raw.index H≤5):pderiv 3 (pderiv 3 H)=0:=by
 rw[H.as_sum,map_sum,map_sum]
 refine sum_eq_zero fun x hx=> ?_
 have h₀:ord x ≤5:=(Finset.le_sup (f:=Finsupp.weight Fin.val) hx).trans hh
 rw[ad8] at h₀
 have he:x 3=0∨x 3=1:=by omega
 rw[aGq]
 change pderiv 3 (pderiv 3 (aLs x (H.coeff x)*xx 3^x 3))=0
 rcases he with he|he<;>simp[he,aLt]
end aaa.aeV
end
end
/- AsterSprigBundle71 -/
section
/-! A single polynomial recording all local contact orders at the designated hits. -/
noncomputable section
namespace aaa.aeV
open adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}
variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}
def aLv(pin:ι→k)(J:Finset ι)(μ:ι→ℕ):=
 ∏i∈J,aGn (pin i)^μ i
theorem aLz(pin:ι→k)(J:Finset ι)(μ:ι→ℕ):
  (aLv pin J μ).Monic:=
 Polynomial.monic_prod_of_monic _ _ fun _ _=>(Polynomial.monic_X_sub_C _).pow _
theorem aLw(pin:ι→k)(J:Finset ι)(μ:ι→ℕ):
  (aLv pin J μ).natDegree=∑i∈J,μ i:=by
 rw[aLv,Polynomial.natDegree_prod_of_monic _ _
  (fun i _=>(Polynomial.monic_X_sub_C _).pow _)]
 simp[aGn,Polynomial.natDegree_pow]
theorem aLx(hi:Function.Injective pin)
  (hx:∀i∈J,aGn (pin i)^μ i∣P):aLv pin J μ∣P:=
 prod_dvd_of_coprime (fun _ _ _ _ he=>
  (Polynomial.pairwise_coprime_X_sub_C hi he).pow_left.pow_right) hx
theorem aLy(hi:Function.Injective pin)
  (hx:∀i∈J,aGg (pin i)^μ i∣F):cc (aLv pin J μ)∣F:=by
 rw[C_dvd_iff_dvd_coeff]
 refine fun x=>aLx hi fun i hj=> ?_
 have he:=hx i hj
 rw[aGg,←map_pow,C_dvd_iff_dvd_coeff] at he
 exact he x
theorem aLV{i:ι}(hi:i∈J):aGn (pin i)∣akH pin J:=
 dvd_prod_of_mem _ hi
theorem aLW(hi:Function.Injective pin)
  (hf:∀i∈J,aGg (pin i)^(μ i-j)∣F):
  cc (aLv pin J μ)∣cc ((akH pin J)^j)*F:=by
 apply aLy hi
 intro i hj
 have hx:aGg (pin i)^j∣cc ((akH pin J)^j):=by
  rw[map_pow]
  exact pow_dvd_pow_of_dvd (map_dvd cc (aLV hj)) _
 have hd:=mul_dvd_mul hx (hf i hj)
 rw[←pow_add] at hd
 exact(pow_dvd_pow _ (by omega)).trans hd
theorem Slope.twice(hf:Slope g L F):Slope g L (2*F):=by
 rw[two_mul]
 exact hf.add hf
theorem aMl(hi:Function.Injective pin)
  (hf:∀i∈J,aGg (pin i)^(μ i-j)∣F)(hF:aJd g h F):
  ∃Q:ahI k,cc (aLv pin J μ)*Q=cc ((akH pin J)^j)*F ∧
   Slope g ((j:ℤ)*J.card+h-↑(∑i∈J,μ i)) Q:=by
 obtain⟨Q,hq⟩:=aLW hi hf
 refine⟨Q,hq.symm,?_⟩
 have hl:((akH pin J)^j).natDegree≤j*J.card:=by
  rw[Polynomial.natDegree_pow,akI]
 have he:=aMi.mpr ((aJd.const hl g).mul hF)
 rw[hq] at he
 have hx:=Slope.cancel (aLz ..).ne_zero he
 rwa[aLw,Nat.cast_add,Nat.cast_mul] at hx
end aaa.aeV
end
end
/- AsterSprigHit71 -/
section
/-! Regular hit data and the constant term of the perturbed physical substitution. -/
noncomputable section
namespace aaa.aeV
open adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}
variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}
theorem aL3(P Z₀:Polynomial k)(i:Coord):
  constantCoeff (aJH P Z₀ i)=state P i:=by
 rw[aJH,Pi.add_apply,aJf]
 fin_cases i<;>simp
theorem aMr(P Z₀:Polynomial k)(F:ahI k):
  constantCoeff (aeval (aJH P Z₀) F)=eval (state P) F:=by
 induction F using MvPolynomial.induction_on with
 | C p=>rw[aeval_C,algebraMap_eq,constantCoeff_C,eval_C]
 | add F G h₁ h₂=>rw[map_add,map_add,map_add,h₁,h₂]
 | mul_X F i ih=>rw[map_mul,map_mul,map_mul,ih,aeval_X,aL3,eval_X]
theorem aBT(h:pderiv 3 (pderiv 3 F)≠0)(d:ℕ):
  altitude d (pderiv 3 (pderiv 3 F))+2*d≤altitude d F:=by
 have h₁:=aKW 3 h d
 have h₂:=aKW 3 (show pderiv 3 F≠0 from fun he=>h (by rw[he,map_zero])) d
 omega
structure Hit(pin msg:ι→k) (J:Finset ι) (μ:ι→ℕ) (H:ahI k)
  (P Z₀:Polynomial k)(d γ δ g:ℕ):Prop where
 inj:Function.Injective pin
 count:J.card=d+γ
 degree:P.natDegree≤d
 aL8:Z₀.natDegree≤d+g
 akt:∀i∈J,P.eval (pin i)=msg i
 zero:∀i∈J,Z₀.eval (pin i)=0
 adO:∀i,ajj (pin i) (msg i) H (μ i)
 mass:(∑i∈J,μ i)+δ=altitude d H+γ
 acv:eval (state P) H=0
 regular:eval (state P) (pderiv 3 H)≠0
namespace Hit
variable[CharP k 2130706433](ctx:Hit pin msg J μ H P Z₀ d γ δ g)
include ctx
theorem cut(hf:∀i,aGg (pin i)^(μ i-j)∣aHn (pin i) (msg i) F)
  (ht:F≠0→altitude d F+j*d≤altitude d H):
  ∃Q:ahI k,cc (aLv pin J μ)*Q=cc ((akH pin J)^j)*aeval (aJH P Z₀) F ∧
   Slope g ((δ:ℤ)-γ+j*γ) Q∧(F=0→Q=0):=by
 by_cases he:F=0
 · exact⟨0,by rw[he,map_zero,mul_zero,mul_zero],Slope.zero _ _,fun _=>rfl⟩
 have hx (i) (hi:i∈J):=aJK (ctx.akt i hi) (ctx.zero i hi) (hf i)
 obtain⟨Q,hq,hQ⟩:=aMl ctx.inj hx (aJL ctx.degree ctx.aL8 le_rfl)
 refine⟨Q,hq,hQ.mono ?_,fun hz=>(he hz).elim⟩
 have hh:=ht he
 have hs:=ctx.mass
 rw[ctx.count,Nat.cast_add,mul_add]
 have hh':=Int.ofNat_le.mpr hh
 rw[Nat.cast_add,Nat.cast_mul] at hh'
 omega
end Hit
end aaa.aeV
end
end
/- AsterSprigNormalize71 -/
section
/-! The three normalized coefficients after factoring out every hit multiplicity. -/
noncomputable section
namespace aaa.aeV
open adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}
variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}
theorem aMw[CharP k 2130706433]{T:Type} [CommRing T](φ:Polynomial k →+* T):
  IsUnit (2:T):=
 isUnit_of_dvd_unit ⟨3,by norm_num⟩ (aI7 φ)
namespace Hit
variable[CharP k 2130706433](ctx:Hit pin msg J μ H P Z₀ d γ δ g)
include ctx
theorem low:∃F:ahI k,cc (aLv pin J μ)*F=2*aeval (aJH P Z₀) H ∧
  Slope g ((δ:ℤ)-γ) F∧constantCoeff F=0:=by
 obtain⟨F,hf,hF,_⟩:=ctx.cut (j:=0) (F:=H)
  (fun i=>(ctx.adO i).divides) (fun _=>by simp)
 rw[pow_zero,map_one,one_mul] at hf
 have hx:=congrArg constantCoeff hf
 rw[map_mul,constantCoeff_C,aMr,ctx.acv] at hx
 have he:=(mul_eq_zero.mp hx).resolve_left (aLz pin J μ).ne_zero
 exact⟨2*F,by rw[mul_left_comm,hf],by simpa using hF.twice,by rw[map_mul,he,mul_zero]⟩
theorem middle:∃G:ahI k,cc (aLv pin J μ)*G=
  2*(cc (akH pin J)*aeval (aJH P Z₀) (pderiv 3 H)) ∧
  Slope g δ G∧constantCoeff G≠0:=by
 obtain⟨G,hg,hG,_⟩:=ctx.cut (j:=1) (F:=pderiv 3 H)
  (fun i=>abG (ctx.adO i).divides)
  (fun hh=>by rw[one_mul];exact aKW _ hh d)
 rw[pow_one] at hg
 have hx:=congrArg constantCoeff hg
 rw[map_mul,map_mul,constantCoeff_C,constantCoeff_C,aMr] at hx
 have he:constantCoeff G ≠0:=by
  intro hz
  rw[hz,mul_zero] at hx
  exact mul_ne_zero (aJv _ _) ctx.regular hx.symm
 refine⟨2*G,by rw[mul_left_comm,hg],?_,?_⟩
 · apply hG.twice.mono
   simp
 rw[map_mul,map_ofNat]
 exact mul_ne_zero (aMw (RingHom.id (Polynomial k))).ne_zero he
theorem high:∃F:ahI k,cc (aLv pin J μ)*F=
  cc ((akH pin J)^2)*aeval (aJH P Z₀) (pderiv 3 (pderiv 3 H)) ∧
  Slope g ((γ:ℤ)+δ) F∧(Raw.index H≤5→F=0):=by
 have hp (i:ι):aGg (pin i)^(μ i-2)∣aHn (pin i) (msg i) (pderiv 3 (pderiv 3 H)):=by
  have hx:=abG (abG (ctx.adO i).divides)
  rw[Nat.sub_sub] at hx
  exact hx
 obtain⟨F,hf,hF,he⟩:=ctx.cut hp (fun hh=>aBT hh d)
 exact⟨F,hf,hF.mono (by push_cast;omega),fun h=>he (aMc h)⟩
end Hit
end aaa.aeV
end
end
/- AsterSprigScaled71 -/
section
/-! The corrected arc and the exact identity linking the normalized and unnormalized equations. -/
noncomputable section
namespace aaa.aeV
open adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}
variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}
def agt(P Z₀ A:Polynomial k):Coord→ahI k:=fun i=>aLJ A (aJH P Z₀ i)
def aLC(P Z₀ A W:Polynomial k)(Q:ahI k):=
 raise (agt P Z₀ A) (cc W*Q)
theorem aLY(P Z₀ A:Polynomial k)(F:ahI k):
  aeval (agt P Z₀ A) F=aLJ A (aeval (aJH P Z₀) F):=by
 induction F using MvPolynomial.induction_on with
 | C p=>rw[aeval_C,aeval_C,algebraMap_eq,algHom_C,algebraMap_eq]
 | add F G h₁ h₂=>rw[map_add,map_add,map_add,h₁,h₂]
 | mul_X F i ih=>rw[map_mul,map_mul,map_mul,ih,aeval_X,aeval_X];rfl
theorem asp(hh:Raw.index H≤8)
  (hf:cc B*F=2*aeval (aJH P Z₀) H)
  (hg:cc B*G=2*(cc W*aeval (aJH P Z₀) (pderiv 3 H)))
  (hr:cc B*R=cc (W^2)*aeval (aJH P Z₀) (pderiv 3 (pderiv 3 H)))
  (A:Polynomial k)(Q:ahI k):
  2*aeval (aLC P Z₀ A W Q) H =
   cc B*(aLJ A F+aLJ A G*Q+aLJ A R*Q^2):=by
 have h₁:=congrArg (aLJ A) hf
 have h₂:=congrArg (aLJ A) hg
 have h₃:=congrArg (aLJ A) hr
 simp only[map_mul,map_ofNat,algHom_C,algebraMap_eq,map_pow] at h₁ h₂ h₃
 rw[aLC,aAY hh]
 simp only[aLY]
 rw[mul_add (cc B),mul_add (cc B),←mul_assoc (cc B),←mul_assoc (cc B),
  h₁,h₂,h₃]
 ring
theorem aLH[CharP k 2130706433](hf:aLr n (2*F)):aLr n F:=by
 obtain⟨u,hu⟩:=(aMw (cc)).exists_left_inv
 have hx:=hf.left u
 rwa[←mul_assoc,hu,one_mul] at hx
end aaa.aeV
end
end
/- AsterSprigLift71 -/
section
/-! At each regular hit set, a polynomial chart of arbitrary finite precision exists. -/
noncomputable section
namespace aaa.aeV
open adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}
variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}
structure Lift(P Z₀ W:Polynomial k) (H:ahI k) (γ g p n:ℕ)
  (A:Polynomial k)(Q:ahI k):Prop where
 ne:A≠0
 height:A.natDegree≤p
 zero:constantCoeff Q=0
 slope:Slope (g+p) (-(γ:ℤ)) Q
 depth:aLr (n+1) (aeval (aLC P Z₀ A W Q) H)
namespace Hit
variable[CharP k 2130706433](ctx:Hit pin msg J μ H P Z₀ d γ δ g)
include ctx
theorem lift(hh:Raw.index H≤8)(he:e=1∧Raw.index H≤5∨e=2)(n:ℕ):
  ∃A Q,Lift P Z₀ (akH pin J) H γ g (e*δ) n A Q:=by
 obtain⟨F,hf,hF,hf₀⟩:=ctx.low
 obtain⟨G,hg,hG,hg₀⟩:=ctx.middle
 obtain⟨R,hr,hR,hr₀⟩:=ctx.high
 have he':e=1∧R=0∨e=2:=he.imp_left fun h=>⟨h.1,hr₀ h.2⟩
 obtain⟨Q,hq,hQ,h⟩:=solve hF hf₀ hG hR he' rfl n
 refine⟨constantCoeff G^e,Q,pow_ne_zero _ hg₀,?_,hq,hQ,?_⟩
 · rw[Polynomial.natDegree_pow]
   exact Nat.mul_le_mul_left _ (aL2 hG)
 apply aLH
 rw[asp hh hf hg hr]
 exact h.left _
end Hit
theorem aLN(hA:A.natDegree≤p)(hF:aJd g d F):aJd (g+p) d (aLJ A F):=by
 simpa using aMi.mp (aLM hA (aMi.mpr hF) 1)
theorem aLZ(hp:P.natDegree≤d)(hz:Z₀.natDegree≤d+g)
  (ha:A.natDegree≤p)(i:Coord):aJd (g+p) d (agt P Z₀ A i):=
 aLN ha (aJI hp hz i)
theorem Lift.height_top(hx:Lift P Z₀ W H γ g p n A Q)(hw:W.natDegree≤d+γ):
  aJd (g+p) d (cc W*Q):=by
 refine aMi.mp ?_
 have he:=(aMi.mpr (aJd.const hw (g+p))).mul hx.slope
 exact he.mono (by push_cast;omega)
theorem Lift.aLP(hx:Lift P Z₀ W H γ g p n A Q)(hp:P.natDegree≤d)
  (hz:Z₀.natDegree≤d+g)(hw:W.natDegree≤d+γ)(i:Coord):
  aJd (g+p) d (aLC P Z₀ A W Q i):=by
 have ht:=aLZ hp hz hx.height
 fin_cases i
 · exact ht 0
 · exact ht 1
 · exact ht 2
 · exact(ht 3).add (hx.height_top hw)
end aaa.aeV
end
end
/- AsterSprigTrial71 -/
section
/-! Trial substitution preserves the full grid chart and the pole residue. -/
noncomputable section
namespace aaa.aeV
open adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}
variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}
theorem aL7{v:Coord→ahI k}(hv:aIu (aGg α) (cc (Polynomial.C β)) v)
  (hf:aGg α∣F):aIu (aGg α) (cc (Polynomial.C β)) (raise v F):=by
 have he:adI.defect (aGg α) (cc (Polynomial.C β)) (raise v F)=
   adI.defect (aGg α) (cc (Polynomial.C β)) v-(aGg α)^3*F:=by
  simp only[adI.defect,raise,Matrix.cons_val]
  ring
 rw[aIu,he]
 refine dvd_sub hv ?_
 rw[pow_succ]
 exact mul_dvd_mul_left _ hf
theorem aL0(hp:P.eval α=β)(hz:Z₀.eval α=0)(A:Polynomial k):
  aIu (aGg α) (cc (Polynomial.C β)) (agt P Z₀ A):=by
 have hh:=(aJJ hp hz).map (aLJ A).toRingHom
 change aIu (aLJ A (aGg α)) (aLJ A (cc (Polynomial.C β))) (agt P Z₀ A) at hh
 rwa[aGg,algHom_C,algHom_C,algebraMap_eq] at hh
theorem aLD(hp:P.eval α=β)(hz:Z₀.eval α=0)
  (hw:aGn α∣W)(A:Polynomial k)(Q:ahI k):
  aIu (aGg α) (cc (Polynomial.C β)) (aLC P Z₀ A W Q):=
 aL7 (aL0 hp hz A) (dvd_mul_of_dvd_left (map_dvd cc hw) _)
theorem aLE(hd:D∣Z₀)(P A W:Polynomial k)(Q:ahI k):
  cc D∣aLC P Z₀ A W Q 0-cc P:=by
 change cc D∣aLJ A (aJH P Z₀ 0)-cc P
 rw[aJH,Pi.add_apply,aJf]
 change cc D∣aLJ A (cc P+xx 0*cc Z₀)-cc P
 rw[map_add,map_mul,algHom_C,algHom_C,algebraMap_eq,add_sub_cancel_left]
 exact dvd_mul_of_dvd_right (map_dvd cc hd) _
theorem aMu{v:Coord→ahI k}(ht:∀i,aJd g d (v i))
  (hf:altitude d F≤h):aJd g h (aeval v F):=by
 rw[F.as_sum,map_sum]
 refine aJd.sum fun x hx=> ?_
 have he:=aFw.mp hf x hx
 rw[adW,mul_add,mul_add,mul_add,←add_assoc,←add_assoc,←add_assoc] at he
 rw[aGq]
 simp only[map_mul,map_pow,aeval_C,aeval_X,algebraMap_eq]
 exact(((((aJd.const (P:=F.coeff x) le_rfl g).mul ((ht 0).pow _)).mul
  ((ht 1).pow _)).mul ((ht 2).pow _)).mul ((ht 3).pow _)).mono he
end aaa.aeV
end
end
/- AsterSprigCoefficient71 -/
section
/-! Actual corrected coefficients inherit all local divisibilities and the reduced height at infinity. -/
noncomputable section
namespace aaa.aeV
open adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}
variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}
open aab
variable{v₀:Coord→ahI k}{T:ahJ k}{S:ajz k}{z:k}
theorem aMo(hh:aLr (n+1) (aeval v₀ H))(hx:x.degree≤n)(G:ahI k):
  (aeval v₀ (F-H*G)).coeff x=(aeval v₀ F).coeff x:=by
 rw[map_sub,map_mul,MvPolynomial.coeff_sub,
  aLF.mp (hh.right _) _ (Nat.lt_succ_of_le hx),sub_zero]
theorem aMn(hh:aLr (n+1) (aeval v₀ H))(hx:x.degree≤n)
  (he:H∣F-G):(aeval v₀ F).coeff x=(aeval v₀ G).coeff x:=by
 obtain⟨Q,hQ⟩:=he
 rw[←aMo (F:=F) hh hx Q,←hQ,sub_sub_cancel]
theorem aMq(hh:aLr (n+1) (aeval v₀ H))(hx:x.degree≤n)
  (ht:∀i,aJd g d (v₀ i))(hp:T∈ank H l a w d b r)
  (z:k)(i:ℕ)(he:(aeval v₀ (aHC z i T)).coeff x≠0):
  ((aeval v₀ (aHC z i T)).coeff x).natDegree+r<b+g*x.degree:=by
 obtain⟨A,hA,G,hG,hd⟩:=aLR hp z i
 have hg:=aMn hh hx hd
 rw[map_mul,aeval_C,algebraMap_eq,MvPolynomial.coeff_C_mul] at hg
 have hG':G≠0:=fun hz=>mul_ne_zero hA he (hg.trans (by rw[hz,map_zero];rfl))
 obtain⟨y,hy⟩:=support_nonempty.mpr hG'
 have hp':=(Nat.zero_le _).trans_lt (aGx.mp hG _ hy).2
 have hh':=((aGA hp').mp hG).2
 have hh₁:=aMu ht (F:=G) le_rfl x
 rw[←hg,Polynomial.natDegree_mul hA he] at hh₁
 omega
theorem aMp[CharP k 2130706433](hh:aLr (n+1) (aeval v₀ H))(hx:x.degree≤n)
  (hv:aIu (aGg α) (cc (Polynomial.C β)) v₀)
  (hf:aGg α^m∣aHn α β (F-H*G)):
  aGn α^m∣(aeval v₀ F).coeff x:=by
 rw[←aMo (F:=F) hh hx G]
 have hd:aGg α^m∣aeval v₀ (F-H*G):=hv.as3 cc hf
 rw[aGg,←map_pow,C_dvd_iff_dvd_coeff] at hd
 exact hd x
theorem aMs(hh:aLr (n+1) (aeval v₀ H))(hx:x.degree≤n)
  (hc:IsCoprime D A)(hd:cc D^m∣aeval v₀ (cc (A^l)*F-H*G)):
  D^m∣(aeval v₀ F).coeff x:=by
 rw[←map_pow,C_dvd_iff_dvd_coeff] at hd
 have hu:=hd x
 rw[aMo hh hx,map_mul,aeval_C,algebraMap_eq,MvPolynomial.coeff_C_mul] at hu
 exact hc.pow_left.pow_right.dvd_of_dvd_mul_left hu
end aaa.aeV
end
end
/- AsterSprigZero71 -/
section
/-! Direct root counting with the label loss and the separant slack included. -/
noncomputable section
namespace aaa.aeV
open adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}
variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}
open aab
variable{v₀:Coord→ahI k}{T:ahJ k}{S:ajz k}{z:k}
theorem aMt(hd:D≠0)(hi:Function.Injective pin)
  (hs:∀i∈J,IsCoprime D (aGn (pin i)))(hp:P≠0)
  (hh:∀i∈J,aGn (pin i)^(μ i)∣P)(hr:D^m∣P):
  D.natDegree*m+(∑i∈J,μ i)≤P.natDegree:=by
 have hc:IsCoprime D (aLv pin J μ):=
  IsCoprime.prod_right fun i hi=>(hs i hi).pow_right
 have he:=hc.pow_left.mul_dvd hr (aLx hi hh)
 have ht:=Polynomial.natDegree_le_of_dvd he hp
 rwa[Polynomial.natDegree_mul (pow_ne_zero _ hd) (aLz ..).ne_zero,
  Polynomial.natDegree_pow,mul_comm m,aLw] at ht
theorem aMb(L δ γ u N h b s x y:ℕ)
  (hs:s+δ=L+γ)(hb:b+e*(L+γ)=m*N+h*a)
  (hv:m*N≤y+e*s)(hf:h*(a-i)+y≤x)
  (ht:x+r<b+(g+u*δ)*j)(hj:g*j+h*i≤r)(hi:u*j≤e):False:=by
 rw[←hs,mul_add] at hb
 rw[add_mul,mul_right_comm u] at ht
 have h₁:=Nat.mul_le_mul_right δ hi
 have h₂:h*a≤h*(a-i)+h*i:=by
  rw[←mul_add]
  exact Nat.mul_le_mul_left h (by omega)
 omega
theorem aL4(hh:aLr (n+1) (aeval v₀ H))(hx:x.degree≤n)
  (hc:IsCoprime D S.determinant)(hr:S.residue D z P)
  (hv:cc D∣v₀ 0-cc P)
  (hp:T∈aKo pin msg μ H D (S.swap l) l a w d b)(i:ℕ):
  D^(a-i)∣(aeval v₀ (aHC z i T)).coeff x:=by
 have he:(aeval v₀).toRingHom (cc D) ∣
   (aeval v₀).toRingHom (xx 0)-(aeval v₀).toRingHom (cc P):=by
  simpa only[AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_C,algebraMap_eq,aeval_X]
   using hv
 obtain⟨G,hG⟩:=aLT hr he hp i
 apply aMs (G:=G) (l:=l) hh hx hc
 change (aeval v₀ (cc D))^(a-i)∣aeval v₀ _ at hG
 rwa[aeval_C,algebraMap_eq] at hG
end aaa.aeV
end
end
/- AsterSprigVanish71 -/
section
/-! Counting trial roots forces every coefficient in the indicated weighted triangle to vanish. -/
noncomputable section
namespace aaa.aeV
open adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{δ ε γ:ℕ}
variable{ι:Type}{pin msg:ι→k}
variable{J:Finset ι}{μ:ι→ℕ}{Z₀:Polynomial k}
open aab
variable{v₀:Coord→ahI k}{T:ahJ k}{S:ajz k}{z:k}
namespace Hit
variable[CharP k 2130706433](ctx:Hit pin msg J μ H P Z₀ d γ δ g)
include ctx
theorem cancel(hl:Lift P Z₀ (akH pin J) H γ g (ε*δ) n A Q)
  (hd:D≠0)(hz:D∣Z₀)(hs:∀i∈J,IsCoprime D (aGn (pin i)))
  (hc:IsCoprime D S.determinant)(hr:S.residue D z P)
  (hp:T∈axa (aKo pin msg (fun i=>m-e*μ i) H D (S.swap l) l a w d b) H l a w d b r)
  (hb:b+e*(altitude d H+γ)=m*J.card+D.natDegree*a)
  (hx:x.degree≤n)(h₁:g*x.degree+D.natDegree*i≤r)(h₂:ε*x.degree≤e):
  (aeval (aLC P Z₀ A (akH pin J) Q) (aHC z i T)).coeff x=0:=by
 by_contra he
 have ht:=aMq hl.depth hx
  (hl.aLP ctx.degree ctx.aL8 (by rw[akI,ctx.count])) hp.2 z i he
 have hg:=aLQ hp.1 z i
 have hv:=aL4 hl.depth hx hc hr (aLE hz _ _ _ _) hp.1 i
 have hu (j) (hj:j∈J):aGn (pin j)^(m-e*μ j) ∣
   (aeval (aLC P Z₀ A (akH pin J) Q) (aHC z i T)).coeff x:=by
  obtain⟨G,hG⟩:=hg j
  exact aMp hl.depth hx
   (aLD (ctx.akt j hj) (ctx.zero j hj) (aLV hj) A Q) hG
 exact aMb _ _ _ _ _ _ _ _ _ _ ctx.mass hb (aLp J μ e m)
  (aMt hd ctx.inj hs he hu hv) ht h₁ h₂
end Hit
end aaa.aeV
end
end
/- AsterSprigArrange71 -/
section
/-! Invert the scaled motion on the uncorrected chart, carrying vanishing to ordinary sample order. -/
noncomputable section
namespace aaa.aeV
open adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{g:ℕ}{A B P D W:Polynomial k}{L M:ℤ}
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
variable{Z₀:Polynomial k}{y₀ y₁:Coord→MvPolynomial Coord E}
 {ψ:MvPolynomial Coord E →ₐ[E] MvPolynomial Coord E}
 {u₀:MvPolynomial Coord E}{Φ:Type} [Field Φ]
 {φ:MvPolynomial Coord E →+* Φ}
theorem aL9(hy:∀i,CE (ν A)*y₁ i=y₀ i)(F:ahI k):
  aeval y₁ (toE (aLJ A F))=aeval y₀ (toE F):=by
 induction F using MvPolynomial.induction_on with
 | C p=>rw[algHom_C,algebraMap_eq,map_C,aeval_C,aeval_C]
 | add F G h₁ h₂=>simp only[map_add,h₁,h₂]
 | mul_X F i ih=>
  simp only[map_mul,ih,aLO,map_C,map_X,aeval_C,algebraMap_eq,aeval_X,hy]
theorem aMa[CharP k 2130706433](hz:Z₀≠0)(ha:A≠0)(P:Polynomial k):
  ∃ψ:MvPolynomial Coord E →ₐ[E] MvPolynomial Coord E,
   (∀n F,aLr n F→ψ (toE F)∈afE (point E P) n) ∧
   (∀i,ψ (toE (agt P Z₀ A i))=XE i):=by
 obtain⟨y,hy,he⟩:=adI.inverse (E:=E) hz
 let t (i:Coord):=CE (ν A)⁻¹*y i
 have hu (i):CE (ν A)*t i=y i:=by
  have h:ν A≠0:=(map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr ha
  rw[show t i=_ from rfl,←mul_assoc,←map_mul,mul_inv_cancel₀ h,map_one,one_mul]
 refine⟨(around (-point E P)).comp (aeval t),?_,?_⟩
 · intro n F hf
   change around (point E P) (around (-point E P) (aeval t (toE F)))∈idealOfVars Coord E^n
   rw[amj]
   refine apm (F:=aeval t)
    (fun i=>by rw[aeval_X];exact Ideal.mul_mem_left _ _ (hy i)) ?_
   rw[mem_pow_idealOfVars_iff']
   intro x hx
   rw[coeff_map,aLF.mp hf x hx,map_zero]
 intro i
 rw[AlgHom.comp_apply,agt,aL9 hu]
 have hi:=adI.arrange (P:=P) y he (xx i)
 rw[aeval_X,map_X] at hi
 rw[hi]
 simpa using amj (-point E P) (XE i)
end aaa.aeV
end
end
end
end
section
/- AsterBannerTailBox71 -/
section
/-! The extra grading restricted to the second and third derivatives. -/
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv MvPolynomial aae abk.Geometry abk.agR
local notation "Coord" => Fin 4
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
def ben(i:Coord):=i.val-1
def bep(x:Shape):=Finsupp.weight ben x
theorem ber(x:Shape):bep x=x 2+2*x 3:=by
 rw[bep,Finsupp.weight_eq_sum]
 simp[Fin.sum_univ_succ,smul_eq_mul,ben]
 omega
def bet(F:MvPolynomial Coord E):=weightedTotalDegree ben F
def beI(a w r:ℕ):=(adI.entries a w w).filter (fun x=>bep x<r)
def beJ(E:Type)[Field E](a w r:ℕ):=
 restrictSupport E (↑(beI a w r):Set Shape)
theorem beo:x∈beI a w r↔x.degree≤a∧ord x≤w∧bep x<r:=by
 rw[beI,mem_filter,entry,ad8]
 omega
theorem bes:F∈beJ E a w r↔ ∀x∈F.support,x∈beI a w r:=
 mem_restrictSupport_iff E
theorem beO(a w:ℕ):Monotone (beJ E a w):=by
 intro r s hrs F hF
 refine bes.mpr fun x hx=> ?_
 obtain⟨hx,hh,ht⟩:=beo.mp (bes.mp hF x hx)
 exact beo.mpr ⟨hx,hh,ht.trans_le hrs⟩
theorem beM(hn:F≠0):F∈beJ E a w r↔
  F.totalDegree≤a∧idx F≤w∧bet F<r:=by
 rw[bes]
 constructor
 · intro h
   obtain⟨x,hx,hg⟩:=F.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y=>Finsupp.weight ben y)
   refine⟨Finset.sup_le fun x hx=>(beo.mp (h x hx)).1,
    Finset.sup_le fun x hx=>(beo.mp (h x hx)).2.1,?_⟩
   rw[bet,weightedTotalDegree,hg]
   exact(beo.mp (h x hx)).2.2
 rintro ⟨ha,hw,hr⟩ x hx
 exact beo.mpr ⟨(le_totalDegree hx).trans ha,(agZ Fin.val F _ hx).trans hw,
  (agZ ben F _ hx).trans_lt hr⟩
instance beL:Module.Finite E (beJ E a w r):=
 Module.Finite.of_basis (basisRestrictSupport E _)
theorem beR(E:Type)[Field E](a w r:ℕ):
  finrank E (beJ E a w r)=(beI a w r).card:=by
 rw[beJ,finrank_eq_card_basis (basisRestrictSupport E _)]
 exact Fintype.card_coe _
end aaa.aab
end
end
/- AsterBannerTailLaw71 -/
section
/-! Principal kernel of the extra index filtration and its exact cost. -/
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv MvPolynomial aae abk.Geometry abk.agR
local notation "Coord" => Fin 4
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
def beC(H:MvPolynomial Coord E)(a w r:ℕ):=
 beJ E (a-H.totalDegree) (w-idx H) (r-bet H)
def beK(φ:MvPolynomial Coord E →ₐ[E] L)(a w r:ℕ):=
 (beJ E a w r).map φ.toLinearMap
instance beS:Module.Finite E (beK φ a w r):=by
 unfold beK
 infer_instance
theorem beP(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w):
  H*F∈beJ E a w r↔F∈beC H a w r:=by
 by_cases he:F=0
 · rw[he,mul_zero]
   exact iff_of_true (zero_mem _) (zero_mem _)
 rw[beM (mul_ne_zero hh he),beC,beM he,totalDegree_mul_of_isDomain hh he,
  idx,bet,aia _ hh he,aia _ hh he]
 unfold idx bet at *
 omega
theorem beN(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)
  (r:ℕ):beJ E a w r⊓LinearMap.ker φ.toLinearMap =
   (beC H a w r).map (LinearMap.mulLeft E H):=by
 ext F
 rw[Submodule.mem_inf,LinearMap.mem_ker]
 change F∈beJ E a w r∧φ F=0↔_
 rw[hp F]
 constructor
 · rintro ⟨hF,G,rfl⟩
   exact⟨G,(beP hh hb hu).mp hF,rfl⟩
 rintro ⟨G,hG,rfl⟩
 exact⟨(beP hh hb hu).mpr hG,dvd_mul_right _ G⟩
theorem beQ(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)(hu:idx H≤w)
  (r:ℕ):finrank E (beK φ a w r)+(beI (a-H.totalDegree) (w-idx H) (r-bet H)).card =
   (beI a w r).card:=by
 have hx:Function.Injective (LinearMap.mulLeft E H):=fun _ _ he=>mul_left_cancel₀ hh he
 have hg:=(φ.toLinearMap.domRestrict (beJ E a w r)).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
  Submodule.map_comap_eq,Submodule.range_subtype,beN hp hh hb hu,ahM _ hx,
  beC,beR,beR] at hg
 exact hg
end aaa.aab
end
end
/- AsterBannerTailRows71 -/
section
/-! Increment in the quotient, expressed by shifted rows of the two boxes. -/
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv MvPolynomial aae abk.Geometry abk.agR
local notation "Coord" => Fin 4
variable{E L:Type} [Field E][Field L][Algebra E L]
 {φ:MvPolynomial Coord E →ₐ[E] L}{x:Shape}
 {F G H:MvPolynomial Coord E}
def bey(a w q t:ℕ):=(adI.entries a w w).filter (fun x=>bep x+q=t)
theorem beH(a w q t:ℕ):
  (beI a w (t+1-q)).card=(beI a w (t-q)).card+(bey a w q t).card:=by
 have he:beI a w (t+1-q)=beI a w (t-q) ∪ bey a w q t:=by
  ext x
  by_cases hx:x∈adI.entries a w w<;>simp[bey,beI,hx]<;>omega
 rw[he,card_union_of_disjoint]
 rw[disjoint_left]
 intro x hx hx'
 have h₁:=(mem_filter.mp hx).2
 have h₂:=(mem_filter.mp hx').2
 omega
theorem beU(φ:MvPolynomial Coord E →ₐ[E] L)(a w:ℕ):
  Monotone (beK φ a w):=
 fun _ _ hrs=>Submodule.map_mono (beO a w hrs)
theorem beV(φ:MvPolynomial Coord E →ₐ[E] L)(a w:ℕ):
  beK φ a w 0=⊥ := by
 apply eq_bot_iff.mpr
 rintro _ ⟨F,hF,rfl⟩
 have hz:F=0:=by
  by_contra he
  exact Nat.not_lt_zero _ ((beM he).mp hF).2.2
 rw[hz,map_zero]
 exact zero_mem _
def bev(a w b u q t:ℕ):=(bey a w 0 t).card-(bey (a-b) (w-u) q t).card
theorem beT(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(t:ℕ):
  finrank E (beK φ a w (t+1))=finrank E (beK φ a w t)+
   bev a w H.totalDegree (idx H) (bet H) t ∧
  (bey (a-H.totalDegree) (w-idx H) (bet H) t).card≤(bey a w 0 t).card:=by
 have hm:=Submodule.finrank_mono (beU φ a w (Nat.le_succ t))
 rw[Nat.succ_eq_add_one] at hm
 have h₁:=beQ hp hh hb hu t
 have h₂:=beQ hp hh hb hu (t+1)
 have he:=beH a w 0 t
 rw[Nat.sub_zero,Nat.sub_zero] at he
 rw[beH,he] at h₂
 unfold bev
 omega
def bem(φ:MvPolynomial Coord E →ₐ[E] L)(l a w t:ℕ):=
 ahN l (beK φ a w t)
theorem beF(φ:MvPolynomial Coord E →ₐ[E] L)(l a w:ℕ):
  Monotone (bem φ l a w):=fun _ _ ht=>afg le_rfl (beU φ a w ht)
theorem beG(φ:MvPolynomial Coord E →ₐ[E] L)(l a w:ℕ):bem φ l a w 0=⊥ := by
 apply eq_bot_iff.mpr
 intro P hP
 rw[Submodule.mem_bot]
 rw[bem,beV] at hP
 apply AddMonoidAlgebra.ext
 apply Finsupp.ext
 intro i
 rw[Polynomial.coeff_zero]
 exact(ag5.mp hP).2 i
instance beD:Module.Finite E (bem φ l a w t):=ahP
theorem beE(hp:principal φ H)(hh:H≠0)(hb:H.totalDegree≤a)
  (hu:idx H≤w)(l t:ℕ):
  finrank E (bem φ l a w (t+1))=finrank E (bem φ l a w t)+
   (l+1)*bev a w H.totalDegree (idx H) (bet H) t:=by
 rw[bem,bem,ahO,ahO,(beT hp hh hb hu t).1,mul_add]
end aaa.aab
end
end
/- AsterBannerProjection71 -/
section
/-! Evaluate label coefficients on the function field of the prime hypersurface. -/
noncomputable section
namespace aaa.aab
open Finset Module
open scoped Classical
variable{k:Type} [Field k]{a b c d e f g h i j l m n p q r s t u v w:ℕ}
open adI Biv
local notation "Coord" => Fin 4
variable{F G H R:ahI k}{P Q S:ahJ k}{D:Polynomial k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
local notation "LC" => Polynomial.C (R:=ahI k)
local notation "LV" => (Polynomial.X : ahJ k)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open aae abk.Geometry abk.agR
variable{L:Type} [Field L][Algebra E L]{φ:MvPolynomial Coord E →ₐ[E] L}
theorem beB(φ:MvPolynomial Coord E →ₐ[E] L)(hP:P∈ahS k l a w):
  project k φ P∈bem φ l a w (w+1):=by
 obtain⟨hd,hf⟩:=ahL.mp hP
 refine ag5.mpr ⟨(Polynomial.natDegree_map_le ..).trans hd,fun i=> ?_⟩
 rw[ahR]
 refine⟨toE (P.coeff i),?_,rfl⟩
 apply bes.mpr
 intro x hx
 rw[Raw.ahK] at hx
 obtain⟨ha,hw,_⟩:=entry.mp (mem_box.mp (hf i) _ hx)
 exact beo.mpr ⟨ha,hw,by rw[ber];rw[ad8] at hw;omega⟩
end aaa.aab
end
end
end
section
section
/-! Count tail slices by parametrizing the second and third derivative exponents. -/
noncomputable section
namespace aaa.beu
open Finset
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w:ℕ}
open adI Biv abk.Geometry.anM
def tails(w t:ℕ):=(aru w).filter (fun x=>x.2.1+2*x.2.2.1=t)
theorem a5f(a w q t:ℕ):
  (aab.bey a w q t).card =
   if q≤t then ∑x∈tails w (t-q),(a+1-atb x) else 0:=by
 by_cases hq:q≤t
 · rw[ite_eq_left hq]
   let f (x:Shape):=if aab.bep x+q=t then 1 else 0
   have he:(aab.bey a w q t).card= ∑x∈adI.entries a w w,f x:=by
    simp[f,aab.bey]
   rw[he,tails,sum_filter]
   refine aG8 a w _ _ fun b c d s _=> ?_
   simp_rw [f,aab.ber]
   change ∑_∈range (a+1-(b+c+d)),(if c+2*d+q=t then 1 else 0) =
    (if c+2*d=t-q then a+1-(b+c+d) else 0)
   simp[show(c+2*d+q=t)=(c+2*d=t-q) from propext (by omega)]
 · rw[ite_eq_right hq,card_eq_zero]
   exact eq_empty_of_forall_notMem fun x hx=>
    hq (by rw[←(mem_filter.mp hx).2];exact Nat.le_add_left ..)
theorem a4V{f:ℕ→ℕ}(h:∀j<n,2*f j+2*j=k+(n-1)):
  2*∑j∈range n,f j=n*k:=by
 have he: ∑j∈range n,(2*f j+2*j)= ∑_∈range n,(k+(n-1)):=
  sum_congr rfl fun j hj=>h j (mem_range.mp hj)
 rw[sum_add_distrib,←mul_sum,←mul_sum,mul_comm 2 (∑j∈range n,j),
  sum_range_id_mul_two,sum_const,card_range,smul_eq_mul,mul_add] at he
 exact Nat.add_right_cancel he
def length(w t:ℕ):=min (t/2+1) (w+t/2+1-2*t)
def rem(w t:ℕ):=w+t/2-2*t
def cut(t:ℕ):=t-t/2
def bex(w t:ℕ)(x:Σ _:ℕ,ℕ):Cell:=
 (x.2,t-2*(t/2-x.1),t/2-x.1,rem w t-x.1-x.2)
theorem a5g:(b,c,d,s)∈tails w t↔b+2*c+3*d+s=w∧c+2*d=t:=by
 rw[tails,mem_filter,art]
theorem beA(a w t:ℕ):
  ∑x∈tails w t,(a+1-atb x) =
   ∑i∈range (length w t), ∑j∈range (rem w t-i+1),(a+1-(j+cut t+i)):=by
 symm
 rw[sum_sigma']
 refine sum_bij' (fun x _=>bex w t x) (fun y _=>⟨t/2-y.2.2.1,y.1⟩)
  ?_ ?_ ?_ ?_ ?_
 · rintro ⟨i,j⟩ hij
   simp only[mem_sigma,mem_range,length,rem] at hij
   rw[bex,a5g]
   simp only[rem];omega
 · rintro ⟨b,c,d,s⟩ h
   rw[a5g] at h
   simp only[mem_sigma,mem_range,length,rem];omega
 · rintro ⟨i,j⟩ hij
   simp only[mem_sigma,mem_range,length] at hij
   change (⟨t/2-(t/2-i),j⟩:Σ _:ℕ,ℕ)=⟨i,j⟩
   rw[show t/2-(t/2-i)=i by omega]
 · rintro ⟨b,c,d,s⟩ h
   rw[a5g] at h
   simp only[bex,rem,Prod.mk.injEq,true_and];omega
 · rintro ⟨i,j⟩ hij
   simp only[mem_sigma,mem_range,length] at hij
   change a+1-(j+cut t+i)=a+1-(j+(t-2*(t/2-i))+(t/2-i))
   unfold cut;omega
def bew(z h n:ℤ):=
 6*n*(z+1)*h-3*(z+1+h)*n*(n-1)+n*(n-1)*(2*n-1)
def vol(a w t:ℕ):=
 (bew (rem w t) (2*(a-cut t:ℕ)+2-(rem w t:ℤ)) (length w t)/12).toNat
theorem families(ha:w≤a)(hn:n≤length w t):
  12*((∑i∈range n,∑j∈range (rem w t-i+1),(a+1-(j+cut t+i)):ℕ):ℤ) =
   bew (rem w t) (2*(a-cut t:ℕ)+2-(rem w t:ℤ)) n:=by
 induction n with
 | zero=>simp[bew]
 | succ n ih=>
  have hn':=hn
  unfold length at hn'
  have hm:rem w t+cut t≤a:=by unfold rem cut;omega
  have hr:n≤rem w t:=by unfold rem;omega
  have hf:2*∑j∈range (rem w t-n+1),(a+1-(j+cut t+n)) =
    (rem w t-n+1)*(2*(a-cut t)+2-rem w t-n):=by
   refine a4V fun j hj=> ?_
   omega
  have hg:=congrArg (fun y:ℕ=>(y:ℤ)) hf
  simp only[Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,
   Nat.cast_sub hr,Nat.cast_sub (by omega:n≤2*(a-cut t)+2-rem w t),
   Nat.cast_sub (by omega:rem w t≤2*(a-cut t)+2)] at hg
  rw[sum_range_succ,Nat.cast_add,mul_add,ih (by omega),Nat.cast_succ]
  unfold bew
  linear_combination 6*hg
theorem volume(ha:w≤a)(t:ℕ):
  ∑x∈tails w t,(a+1-atb x)=vol a w t:=by
 rw[beA,vol,←families ha le_rfl,Int.mul_ediv_cancel_left _ (by decide),Int.toNat_natCast]
def count(a w b u q t:ℕ):=
 vol a w t-(if q≤t then vol (a-b) (w-u) (t-q) else 0)
theorem count_eq(ha:w≤a)(ht:w-u≤a-b)(q t:ℕ):
  aab.bev a w b u q t=count a w b u q t:=by
 rw[aab.bev,a5f,a5f,ite_eq_left (Nat.zero_le _),Nat.sub_zero,volume ha,
  volume ht,count]
end aaa.beu
end
end
end
