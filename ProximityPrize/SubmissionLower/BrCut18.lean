import ProximityPrize.SubmissionLower.BrView18
import ProximityPrize.SubmissionLower.BMDegree18
import ProximityPrize.SubmissionLower.Arc029
import ProximityPrize.SubmissionLower.BrunnMass18
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Brunn18
open Polynomial Finset Module Divisor18
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {N l k m i d:ℕ}{f g:Φ[X]}{S T U Q R:Submodule E Φ}
 {V:Submodule E Φ[X]}
variable{ι κ:Type} [Fintype ι][Fintype κ]{P:ι→Φ[X]}{G:κ→Φ[X]}
def packed(P:ι→Φ[X])(c:ι→Fin N→E):Φ[X]:=
 ∑i, ∑j,c i j•(P i*Polynomial.X^j.val)
def FreeOver(E:Type)[Field E][Algebra E Φ](f:Φ[X])(P:ι→Φ[X]):=
 ∀N:ℕ, ∀c:ι→Fin N→E,f∣packed P c→ ∀i j,c i j=0
theorem packed_sum(P:ι→Φ[X])(G:κ→Φ[X])(c:ι ⊕ κ→Fin N→E):
  packed (Sum.elim P G) c =
  packed P (fun i=>c (.inl i))+packed G (fun i=>c (.inr i)):=by
 simp[packed,Fintype.sum_sum_type]
theorem packed_zero{c:ι→Fin N→E}(h:∀i j,c i j=0):packed P c=0:=by
 simp[packed,h]
theorem free_pair(hp:FreeOver E f P)(hg:FreeOver E 0 G)
  (hd:∀i,f∣G i):FreeOver E 0 (Sum.elim P G):=by
 intro N c h
 rw[zero_dvd_iff,packed_sum] at h
 have hm:f∣packed G (fun i=>c (.inr i)):=by
  apply Finset.dvd_sum
  intro i _
  apply Finset.dvd_sum
  intro j _
  rw[Algebra.smul_def]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (hd i) _) _
 have h₁:=hp N (fun i=>c (.inl i)) (by rw[eq_neg_of_add_eq_zero_left h];exact dvd_neg.mpr hm)
 rw[packed_zero h₁,zero_add] at h
 rintro (i|i)
 · exact h₁ i
 exact hg N (fun i=>c (.inr i)) (zero_dvd_iff.mpr h) i
theorem packed_mult(g:Φ[X])(c:ι→Fin N→E):
  packed (fun i=>g*P i) c=g*packed P c:=by
 simp only[packed,Finset.mul_sum,mul_assoc,mul_smul_comm]
theorem free_step{z:Φ}(hz:z≠0)(hf:f≠0)
  (hp:FreeOver E f P)(hg:FreeOver E (f^k) G):
  FreeOver E (f^(k+1)) (Sum.elim P (fun i=>(f*C z)*G i)):=by
 intro N c h
 rw[packed_sum,packed_mult,pow_succ',mul_assoc f] at h
 have ht:=(dvd_mul_right f (f^k)).trans h
 have h₁:=hp N (fun i=>c (.inl i))
  (by simpa using dvd_sub ht (dvd_mul_right f (C z*packed G (fun i=>c (.inr i)))))
 rw[packed_zero h₁,zero_add] at h
 have h₂:=(mul_dvd_mul_iff_left hf).mp h
 have h₃:f^k∣packed G (fun i=>c (.inr i)):=by
  have hx:=dvd_mul_of_dvd_left h₂ (C z⁻¹)
  rwa[mul_comm _ (C z⁻¹),←mul_assoc,←map_mul,inv_mul_cancel₀ hz,map_one,one_mul] at hx
 rintro (i|i)
 · exact h₁ i
 exact hg N (fun i=>c (.inr i)) h₃ i
end Aster71.Banner.Brunn18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Brunn18
open Polynomial Finset Module Divisor18
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {N l k m i d:ℕ}{f g:Φ[X]}{S T U Q R:Submodule E Φ}
 {V:Submodule E Φ[X]}
variable{ι κ:Type} [Fintype ι][Fintype κ]{P:ι→Φ[X]}{G:κ→Φ[X]}
open Plane.BM18
theorem free_root[Fact (Irreducible f)]{v:ι→Φ}
  (ht:Transcendental E (AdjoinRoot.root f))
  (hi:LinearIndependent (RootBase E f) (fun i=>algebraMap Φ (AdjoinRoot f) (v i))):
  FreeOver E f (fun i=>C (v i)):=by
 intro N c hc
 let K:=RootBase E f
 let x:K:=⟨AdjoinRoot.root f,IntermediateField.mem_adjoin_simple_self E _⟩
 let p:ι→ Polynomial E:=fun i=> ∑j,C (c i j)*Polynomial.X^j.val
 let t (i:ι):=aeval x (p i)
 have hval (i:ι):algebraMap K (AdjoinRoot f) (t i) =
   aeval (AdjoinRoot.root f) (p i):=by
  simp only[t,p,map_sum,map_mul,aeval_C,map_pow,aeval_X,←IsScalarTower.algebraMap_apply]
  rfl
 have hsum: ∑i,t i•algebraMap Φ (AdjoinRoot f) (v i)=0:=by
  have hh:=AdjoinRoot.mk_eq_zero.mpr hc
  rw[packed,map_sum] at hh
  refine Eq.trans (Finset.sum_congr rfl fun i _=> ?_) hh
  rw[Algebra.smul_def,hval]
  simp only[p,map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _=> ?_
  simp only[map_mul,aeval_C,map_pow,aeval_X,Algebra.smul_def,Polynomial.algebraMap_apply,
   AdjoinRoot.mk_C,AdjoinRoot.mk_X]
  rw[mul_assoc,mul_comm (AdjoinRoot.root f^_),IsScalarTower.algebraMap_apply E Φ (AdjoinRoot f)]
  rfl
 intro i j
 have hu:=Fintype.linearIndependent_iff.mp hi t hsum i
 have hp:p i=0:=transcendental_iff_injective.mp ht (by rw[←hval,hu,map_zero,map_zero])
 have hj:=congrArg (fun w:E[X]=>w.coeff j.val) hp
 simpa[p,finsetSum_coeff,coeff_C_mul_X_pow,Fin.val_inj] using hj
end Aster71.Banner.Brunn18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Brunn18
open Polynomial Finset Module Divisor18
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {N l k m i d:ℕ}{f g:Φ[X]}{S T U Q R:Submodule E Φ}
 {V:Submodule E Φ[X]}
variable{ι κ:Type} [Fintype ι][Fintype κ]{P:ι→Φ[X]}{G:κ→Φ[X]}
theorem shifted_independent(hp:FreeOver E 0 P)(N:ℕ):
  LinearIndependent E (fun i:ι×Fin N=>P i.1*Polynomial.X^i.2.val):=by
 apply Fintype.linearIndependent_iff.mpr
 intro c h
 rw[Fintype.sum_prod_type] at h
 have hh:=hp N (fun i j=>c (i,j)) (zero_dvd_iff.mpr h)
 exact fun i=>hh i.1 i.2
def window(Q:Submodule E Φ)(l:ℕ):Submodule E Φ[X] where
 carrier:={P | Within Q P∧P.natDegree≤l}
 zero_mem':=⟨fun _=>by simp,by simp⟩
 add_mem':=by
  rintro P R ⟨hP,ht⟩ ⟨hR,hs⟩
  exact⟨fun i=>by rw[coeff_add];exact Q.add_mem (hP _) (hR _),
   natDegree_add_le_of_degree_le ht hs⟩
 smul_mem':=by
  rintro a P ⟨hp,ht⟩
  exact⟨fun i=>by rw[Polynomial.coeff_smul];exact Q.smul_mem _ (hp _),
   (natDegree_smul_le _ _).trans ht⟩
def record(Q:Submodule E Φ)(l:ℕ):window Q l →ₗ[E] (Fin (l+1)→Q) where
 toFun P j:=⟨P.val.coeff j.val,P.property.1 _⟩
 map_add' P H:=by funext i;apply Subtype.ext;exact coeff_add ..
 map_smul' a P:=by funext i;apply Subtype.ext;exact Polynomial.coeff_smul ..
theorem record_inj:Function.Injective (record Q l):=by
 rw[←LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
 intro P hp
 apply Subtype.ext
 change P.val=0
 ext i
 rw[coeff_zero]
 by_cases hi:i<l+1
 · exact congrArg Subtype.val (congrFun hp ⟨i,hi⟩)
 exact coeff_eq_zero_of_natDegree_lt (P.property.2.trans_lt (by omega))
theorem free_bound[Module.Finite E Q](hp:FreeOver E 0 P)
  (hq:∀i,Within Q (P i)):Fintype.card ι≤finrank E Q:=by
 let l:=Finset.univ.sup (fun i=>(P i).natDegree)
 refine eventual _ _ l ?_
 intro N
 have hb:∀i:ι×Fin N,P i.1*Polynomial.X^i.2.val∈window Q (N+l):=by
  intro i
  constructor
  · intro j
    rw[coeff_mul_X_pow']
    split
    · exact hq _ _
    exact Q.zero_mem
  have hi:(P i.1).natDegree≤l:=Finset.le_sup
   (f:=fun a=>(P a).natDegree) (Finset.mem_univ i.1)
  exact natDegree_mul_le.trans (by rw[natDegree_X_pow];omega)
 let v:ι×Fin N→window Q (N+l):=fun i=>⟨_,hb i⟩
 have hv:LinearIndependent E v:=
  LinearIndependent.of_comp (window Q (N+l)).subtype (shifted_independent hp N)
 have hm:=(hv.map' (record Q (N+l)) (LinearMap.ker_eq_bot.mpr record_inj)).fintype_card_le_finrank
 rw[Fintype.card_prod,Fintype.card_fin,mul_comm] at hm
 simpa only[Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,
  Fintype.card_fin,smul_eq_mul] using hm
end Aster71.Banner.Brunn18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Brunn18
open Polynomial Finset Module Divisor18
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {N l k m i d:ℕ}{f g:Φ[X]}{S T U Q R:Submodule E Φ}
 {V:Submodule E Φ[X]}
variable{ι κ:Type} [Fintype ι][Fintype κ]{P:ι→Φ[X]}{G:κ→Φ[X]}
theorem free_leads{v:ι→Φ}(h:LinearIndependent E v)
  (ht:∀i,(P i).natDegree≤d)(htop:∀i,(P i).coeff d=v i):
  FreeOver E 0 P:=by
 intro N
 induction N with
 | zero=>intro c _ i j;exact Fin.elim0 j
 | succ N ih=>
  intro c hc
  rw[zero_dvd_iff] at hc
  let u:=fun i (j:Fin N)=>c i (Fin.castSucc j)
  have hs:packed P u + ∑i,c i (Fin.last N)•(P i*Polynomial.X^N)=0:=by
   simpa only[packed,Fin.sum_univ_castSucc,Finset.sum_add_distrib,Fin.val_last,
    Fin.val_castSucc,u] using hc
  have h0:(packed P u).coeff (d+N)=0:=by
   simp only[packed,Polynomial.finsetSum_coeff,Polynomial.coeff_smul]
   refine Finset.sum_eq_zero fun i _=>Finset.sum_eq_zero fun j _=> ?_
   rw[coeff_eq_zero_of_natDegree_lt,smul_zero]
   exact natDegree_mul_le.trans_lt (by rw[natDegree_X_pow];have:=ht i;omega)
  have he:=congrArg (fun p:Φ[X]=>p.coeff (d+N)) hs
  simp only[coeff_add,h0,zero_add,finsetSum_coeff,Polynomial.coeff_smul,
   coeff_mul_X_pow,htop,coeff_zero] at he
  have hh:=Fintype.linearIndependent_iff.mp h (fun i=>c i (Fin.last N)) he
  simp only[hh,zero_smul,Finset.sum_const_zero,add_zero] at hs
  intro i j
  refine Fin.lastCases (hh i) ?_ j
  exact fun j=>ih u (zero_dvd_iff.mpr hs) i j
theorem free_lift[Module.Finite E Q](f:Φ[X]):
  ∃P:Fin (finrank E (leader Q f))→Φ[X],
   FreeOver E 0 P∧(∀i,Within Q (P i))∧ ∀i,f∣P i:=by
 letI:Module.Finite E (leader Q f):=Submodule.finiteDimensional_of_le leader_le
 let B:=Module.finBasis E (leader Q f)
 let v:=(leader Q f).subtype ∘ B
 have hb:LinearIndependent E v:=B.linearIndependent.map' _
  (LinearMap.ker_eq_bot.mpr (leader Q f).subtype_injective)
 have hv:∀i,∃d,Flag Q f d (v i):=fun i=>(B i).property
 choose d hd using hv
 let A:=Finset.univ.sup d
 have hw:=fun i=>(hd i).extend (show d i≤A from Finset.le_sup (Finset.mem_univ i))
 unfold Flag at hw
 choose P hp hf ht hh using hw
 exact⟨P,free_leads hb ht hh,hp,hf⟩
end Aster71.Banner.Brunn18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Brunn18
open Polynomial Finset Module Divisor18
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {N l k m i d:ℕ}{f g:Φ[X]}{S T U Q R:Submodule E Φ}
 {V:Submodule E Φ[X]}
open Census Koala73.Geometry Koala73.Loom
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}{a w a' w' b u r:ℕ}
def Stretch(Q:Submodule E Φ)(f:Φ[X])(r:ℕ):Prop:=
 ∃(ι:Type) (_inst:Fintype ι) (P:ι→Φ[X]),Fintype.card ι=r ∧
  FreeOver E f P∧ ∀i,Within Q (P i)
theorem Stretch.bound[Module.Finite E Q](hs:Stretch Q f r):
  finrank E (leader Q f)+r≤finrank E Q:=by
 obtain⟨ι,hι,P,hc,hp,hq⟩:=hs
 obtain⟨G,hg,hG,hd⟩:=free_lift (Q:=Q) f
 have hu:∀i,Within Q (Sum.elim P G i):=by
  rintro (i|i)
  · exact hq i
  exact hG i
 have hw:=free_bound (free_pair hp hg hd) hu
 rwa[Fintype.card_sum,Fintype.card_fin,hc,add_comm] at hw
theorem stretchPow{z:Φ}(hz:z≠0)(hf:f≠0)(hB:Within (face φ d d) (f*C z))
  (hS:Stretch (face φ a w) f r)(m:ℕ):
  Stretch (face φ (d*m+a) (d*m+w)) (f^m) (m*r):=by
 induction m with
 | zero=>
  refine⟨Fin 0,inferInstance,fun _=>0,by simp,?_,?_⟩
  · intro N c h i;exact Fin.elim0 i
  intro i;exact Fin.elim0 i
 | succ m ih=>
  obtain⟨ι,hι,P,hc,hp,hq⟩:=hS
  obtain⟨κ,hκ,G,hn,hg,hv⟩:=ih
  refine⟨ι ⊕ κ,inferInstance,_,?_,free_step hz hf hp hg,?_⟩
  · rw[Fintype.card_sum,hc,hn,Nat.succ_mul,add_comm]
  rintro (i|i)
  · intro j
    exact face_mono (Nat.le_add_left _ _) (Nat.le_add_left _ _) (hq i j)
  · change Within (face φ (d*(m+1)+a) (d*(m+1)+w)) ((f*C z)*G i)
    rw[Nat.mul_succ,Nat.add_comm (d*m),Nat.add_assoc,Nat.add_assoc]
    exact hB.mult (hv i) face_mult
open Plane.BM18
theorem stretchRoot[Fact (Irreducible f)]{v:Fin r→Φ}
  (ht:Transcendental E (AdjoinRoot.root f))
  (hi:LinearIndependent (RootBase E f) (fun i=>algebraMap Φ (AdjoinRoot f) (v i)))
  (hv:∀i,v i∈face φ a w):Stretch (face φ a w) f r:=by
 refine⟨Fin r,inferInstance,_,Fintype.card_fin r,free_root ht hi,?_⟩
 intro i n
 rw[coeff_C]
 split
 · exact hv _
 exact Submodule.zero_mem _
end Aster71.Banner.Brunn18
end
end
section
/-! Counting degrees on the first three coordinates in an independent coefficient field. -/
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Plane.BM18
open Finset Module MvPolynomial
open scoped Classical
variable{a w d j r s n A W:ℕ}
abbrev Shape3:=Fin 3 →₀ ℕ
abbrev Rows3:=Σ _i:ℕ,Σ _k:ℕ,ℕ
def rows3(a w:ℕ):Finset Rows3:=
 (range (w/2+1)).sigma fun i=>(range (w-2*i+1)).sigma fun k=>range (a-i-k+1)
def vector3(t:Rows3):Shape3:=Finsupp.equivFunOnFinite.symm ![t.2.2,t.2.1,t.1]
def slab3(a w:ℕ):Finset Shape3:=
 (rows3 a w).image vector3 |>.filter (fun x=>x.degree≤a)
theorem summary3(x:Shape3):
  x.degree=x 0+x 1+x 2∧Finsupp.weight Fin.val x=x 1+2*x 2:=by
 rw[Finsupp.degree_eq_weight_one,Finsupp.weight_eq_sum,Finsupp.weight_eq_sum]
 simp[Fin.sum_univ_succ,smul_eq_mul,add_assoc]
 omega
theorem slab3_iff{x:Shape3}:x∈slab3 a w↔
  x.degree≤a∧Finsupp.weight Fin.val x≤w:=by
 rw[slab3,mem_filter]
 constructor
 · rintro ⟨hx,he⟩
   obtain⟨t,ht,rfl⟩:=mem_image.mp hx
   refine⟨he,?_⟩
   simp only[rows3,mem_sigma,mem_range] at ht
   rw[(summary3 _).2]
   change t.2.1+2*t.1≤w
   omega
 rintro ⟨hd,hw⟩
 refine⟨mem_image.mpr ⟨⟨x 2,x 1,x 0⟩,?_,?_⟩,hd⟩
 · rw[(summary3 _).1] at hd
   rw[(summary3 _).2] at hw
   simp only[rows3,mem_sigma,mem_range]
   omega
 ext i
 fin_cases i<;>rfl
theorem slab3_rows(h:w≤a):(slab3 a w).card =
  ∑i∈range (w/2+1), ∑k∈range (w-2*i+1),(a-i-k+1):=by
 have hinj:Function.Injective vector3:=by
  rintro ⟨i,k,t⟩ ⟨j,l,u⟩ he
  have hi:i=j:=DFunLike.congr_fun he 2
  have hk:k=l:=DFunLike.congr_fun he 1
  have ht:t=u:=DFunLike.congr_fun he 0
  rw[hi,hk,ht]
 have hh:∀x∈(rows3 a w).image vector3,x.degree≤a:=by
  intro x hx
  obtain⟨t,ht,rfl⟩:=mem_image.mp hx
  simp only[rows3,mem_sigma,mem_range] at ht
  rw[(summary3 _).1]
  change t.2.2+t.2.1+t.1≤a
  omega
 rw[slab3,filter_eq_self.mpr hh,card_image_of_injective _ hinj,rows3]
 simp only[card_sigma,card_range]
theorem row3_eq(h:w≤a){i:ℕ}(hi:i∈range (w/2+1)):
  2*(∑k∈range (w-2*i+1),(a-i-k+1))=(w-2*i+1)*(2*a+2-w):=by
 rw[mem_range] at hi
 have he:(∑k∈range (w-2*i+1),(a-i-k+1))+(∑k∈range (w-2*i+1),k)
   =(w-2*i+1)*(a-i+1):=by
  rw[←sum_add_distrib]
  refine Eq.trans (sum_congr rfl (g:=fun _=>a-i+1) ?_) ?_
  · intro k hk
    rw[mem_range] at hk
    omega
  rw[sum_const,card_range,smul_eq_mul]
 have h₂:=sum_range_id_mul_two (w-2*i+1)
 rw[Nat.add_sub_cancel] at h₂
 have ht:=congrArg ((w-2*i+1)*·)
  (show 2*(a-i+1)=2*a+2-w+(w-2*i) by omega)
 nlinarith
theorem slab3_count(h:w≤a):
  2*(slab3 a w).card=(2*a+2-w)*(w/2+1)*(w+1-w/2):=by
 rw[slab3_rows h,mul_sum]
 refine Eq.trans (sum_congr rfl (g:=fun i=>(w-2*i+1)*(2*a+2-w))
  (fun i hi=>row3_eq h hi)) ?_
 rw[←sum_mul]
 have he:(∑i∈range (w/2+1),(w-2*i+1))+2*∑i∈range (w/2+1),i
   =(w/2+1)*(w+1):=by
  rw[mul_sum,←sum_add_distrib]
  refine Eq.trans (sum_congr rfl (g:=fun _=>w+1) ?_) ?_
  · intro i hi
    rw[mem_range] at hi
    omega
  rw[sum_const,card_range,smul_eq_mul]
 have h₂:=sum_range_id_mul_two (w/2+1)
 rw[Nat.add_sub_cancel] at h₂
 have ht:=congrArg ((w/2+1)*·) (show w+1=w+1-w/2+w/2 by omega)
 have hh:(∑i∈range (w/2+1),(w-2*i+1))=(w/2+1)*(w+1-w/2):=by nlinarith
 rw[hh]
 ring
theorem slab3_upper(h:w≤a):8*(slab3 a w).card≤(2*a+2-w)*(w+2)^2:=by
 have ht:4*(w/2+1)*(w+1-w/2)≤(w+2)^2:=by
  have hh:w/2+1+(w+1-w/2)=w+2:=by omega
  rw[←hh]
  have h₀:=Nat.div_add_mod w 2
  have h₁:=Nat.mod_lt w (by decide:0<2)
  rcases (show w+1-w/2=w/2+1∨w+1-w/2=w/2+2 by omega) with e|e<;>rw[e]<;>nlinarith
 rw[show(8:ℕ)=4*2 by decide,mul_assoc,slab3_count h]
 nlinarith [Nat.mul_le_mul_left (2*a+2-w) ht]
theorem slab3_even(h:w≤a):
  8*(slab3 (6*a) (6*w)).card=(2*(6*a)+2-6*w)*(6*w+2)^2:=by
 rw[show(8:ℕ)=4*2 by decide,mul_assoc,slab3_count (by omega:6*w≤6*a),
  show 6*w/2=3*w by omega,show 6*w+1-3*w=3*w+1 by omega]
 ring
private def cubic(A W:ℤ):=(2*A+2-W)*(W+2)^2
private theorem growth(A W d j:ℕ)(ha:W<A):
  ∃C:ℕ, ∀n:ℕ,
   36*↑(2*d*W^2+j*W*(4*A-3*W):ℕ)*(n:ℤ)^2 ≤
   cubic (6*A*n) (6*W*n)-cubic (6*A*n-d) (6*W*n-j)+C*((n:ℤ)+1):=by
 let L:ℤ:=(12*A-6*W)*(4-(2-(j:ℤ))^2)+
  12*W*(4-(2-2*(d:ℤ)+j)*(2-(j:ℤ)))
 let B:ℤ:=8-(2-2*(d:ℤ)+j)*(2-(j:ℤ))^2
 let C:=(-L).toNat+(-B).toNat
 have hL:0≤L+(C:ℤ):=by unfold C;omega
 have hB:0≤B+(C:ℤ):=by unfold C;omega
 refine⟨C,fun n=> ?_⟩
 have h:0≤(L+(C:ℤ))*n+(B+(C:ℤ)):=
  add_nonneg (mul_nonneg hL (Int.natCast_nonneg _)) hB
 push_cast [show 3*W≤4*A by omega]
 unfold cubic
 dsimp[L,B] at h
 linear_combination h
theorem slab3_estimate(A W d j:ℕ)(hw:0<W)(ha:W<A):
  ∃C:ℕ, ∀n r:ℕ,
   (slab3 (6*A*n) (6*W*n)).card≤r+(slab3 (6*A*n-d) (6*W*n-j)).card →
   9*(2*d*W^2+j*W*(4*A-3*W))*n^2≤2*r+C*(n+1):=by
 obtain⟨C,hC⟩:=growth A W d j ha
 let z:=9*(2*d*W^2+j*W*(4*A-3*W))
 refine⟨C+z*(d+j),?_⟩
 intro n r hr
 by_cases hn:d+j≤n
 · have h₁:d≤6*A*n:=by nlinarith
   have h₂:j≤6*W*n:=by nlinarith
   have h₃:6*W*n-j≤6*A*n-d:=by
    have:=Nat.mul_le_mul_right n (show 6*W+1≤6*A by omega)
    rw[add_mul,one_mul] at this
    omega
   have h₄:W*n≤A*n:=Nat.mul_le_mul_right _ ha.le
   have h₅:6*W*n≤6*A*n:=Nat.mul_le_mul_right _ (by omega)
   have hbig:=slab3_even h₄
   rw[←mul_assoc,←mul_assoc] at hbig
   have hsmall:=slab3_upper h₃
   have hu:=hC n
   unfold cubic at hu
   have hh₁:(↑(2*(6*A*n)+2-6*W*n:ℕ):ℤ)=
     2*(6*A*(n:ℤ))+2-6*W*n:=by
    rw[Int.natCast_sub (by omega)]
    push_cast
    rfl
   have hh₂:(↑(2*(6*A*n-d)+2-(6*W*n-j):ℕ):ℤ)=
     2*(6*A*(n:ℤ)-d)+2-(6*W*n-j):=by
    rw[Int.natCast_sub (by omega)]
    push_cast [h₁,h₂]
    rfl
   have hn':9*(2*d*W^2+j*W*(4*A-3*W))*n^2≤2*r+C*(n+1):=by
    let D:=2*d*W^2+j*W*(4*A-3*W)
    have hu':36*D*n^2+(2*(6*A*n-d)+2-(6*W*n-j))*(6*W*n-j+2)^2 ≤
      (2*(6*A*n)+2-6*W*n)*(6*W*n+2)^2+C*(n+1):=by
     zify
     rw[hh₁,hh₂,Int.natCast_add,Int.natCast_sub h₂]
     push_cast [D]
     dsimp[D] at *
     linarith
    change 9*D*n^2≤_
    have:D*n^2*36+8*(slab3 (6*A*n-d) (6*W*n-j)).card ≤
      8*(slab3 (6*A*n) (6*W*n)).card+C*(n+1):=by nlinarith
    nlinarith
   exact hn'.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) _)
 change z*n^2≤_
 calc
  z*n^2≤z*(d+j)*(n+1):=by
   rw[sq,←mul_assoc]
   exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
  _≤_:=le_trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..)) (Nat.le_add_left ..)
end Aster71.Plane.BM18
end
end
section
/-! The image of the three-axis slab loses at most one translated copy by the principal relation. -/
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Plane.BM18
open Finset Module MvPolynomial
open scoped Classical
variable{a w d j r s n A W:ℕ}
variable{K L:Type} [Field K][Field L][Algebra K L]
 {ψ:MvPolynomial (Fin 3) K →ₐ[K] L}{F G:MvPolynomial (Fin 3) K}
def slabSpace(K:Type)[Field K](a w:ℕ):=
 restrictSupport K (↑(slab3 a w):Set Shape3)
def slabImage(ψ:MvPolynomial (Fin 3) K →ₐ[K] L)(a w:ℕ):=
 (slabSpace K a w).map ψ.toLinearMap
instance slabFinite:Module.Finite K (slabSpace K a w):=
 Module.Finite.of_basis (basisRestrictSupport K _)
instance slabImageFinite:Module.Finite K (slabImage ψ a w):=by
 unfold slabImage
 infer_instance
theorem slabSize(K:Type)[Field K](a w:ℕ):
  finrank K (slabSpace K a w)=(slab3 a w).card:=by
 rw[slabSpace,finrank_eq_card_basis (basisRestrictSupport K _)]
 exact Fintype.card_coe _
theorem slabSpace_iff:G∈slabSpace K a w↔
  G.totalDegree≤a∧G.weightedTotalDegree Fin.val ≤w:=by
 rw[slabSpace,mem_restrictSupport_iff]
 constructor
 · exact fun h=>⟨Finset.sup_le fun x hx=>(slab3_iff.mp (h hx)).1,
    Finset.sup_le fun x hx=>(slab3_iff.mp (h hx)).2⟩
 intro h x hx
 exact slab3_iff.mpr ⟨(le_totalDegree hx).trans h.1,
  (Finset.le_sup (f:=Finsupp.weight Fin.val) hx).trans h.2⟩
theorem slabKernel(hp:∀P,ψ P=0↔F∣P)(hF:F≠0)
  (hd:d≤F.totalDegree)(hj:j≤F.weightedTotalDegree Fin.val)(a w:ℕ):
  slabSpace K a w⊓LinearMap.ker ψ.toLinearMap ≤
   (slabSpace K (a-d) (w-j)).map (LinearMap.mulLeft K F):=by
 intro P hP
 obtain⟨h,h₀⟩:=Submodule.mem_inf.mp hP
 obtain⟨G,rfl⟩:=(hp _).mp (LinearMap.mem_ker.mp h₀)
 refine⟨G,?_,rfl⟩
 by_cases hz:G=0
 · rw[hz];exact zero_mem _
 rw[slabSpace_iff,totalDegree_mul_of_isDomain hF hz,
  weightedTotalDegree_mul _ _ _ hF hz] at h
 apply slabSpace_iff.mpr
 omega
theorem slabRank(hp:∀P,ψ P=0↔F∣P)(hF:F≠0)
  (hd:d≤F.totalDegree)(hj:j≤F.weightedTotalDegree Fin.val)(a w:ℕ):
  (slab3 a w).card≤finrank K (slabImage ψ a w)+(slab3 (a-d) (w-j)).card:=by
 have hg:=(ψ.toLinearMap.domRestrict (slabSpace K a w)).finrank_range_add_finrank_ker
 rw[LinearMap.range_domRestrict,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,
  Submodule.map_comap_eq,Submodule.range_subtype,slabSize] at hg
 have hl:=Submodule.finrank_mono (slabKernel hp hF hd hj a w)
 have h':=hl.trans (Submodule.finrank_map_le _ _)
 rw[slabSize] at h'
 rw[←hg]
 exact Nat.add_le_add_left h' _
theorem slabChoose(ψ:MvPolynomial (Fin 3) K →ₐ[K] L)(a w:ℕ):
  ∃(r:ℕ) (v:Fin r→ Shape3),(∀i,v i∈slab3 a w) ∧
   LinearIndependent K (fun i=>ψ (monomial (v i) 1)) ∧
   finrank K (slabImage ψ a w)=r:=by
 let g: ↥(slab3 a w)→ L:=fun x=>ψ (monomial x.1 1)
 have hg:slabImage ψ a w=Submodule.span K (Set.range g):=by
  rw[slabImage,slabSpace,restrictSupport_eq_span,Submodule.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact⟨⟨x,hx⟩,rfl⟩
  rintro ⟨⟨x,hx⟩,rfl⟩
  exact⟨_,⟨x,hx,rfl⟩,rfl⟩
 obtain⟨ι,h,hh,he,hi⟩:=exists_linearIndependent' K g
 letI:Fintype ι:=Fintype.ofInjective h hh
 let e:=(Fintype.equivFin ι).symm
 refine⟨_,fun i=>(h (e i)).1,fun i=>(h (e i)).2,hi.comp e e.injective,?_⟩
 rw[hg,←he,finrank_span_eq_card hi]
theorem slabGrowth(hp:∀P,ψ P=0↔F∣P)(hF:F≠0)
  (hd:d≤F.totalDegree)(hj:j≤F.weightedTotalDegree Fin.val)
  (hw:0<W)(ha:W<A):
  ∃C:ℕ, ∀n:ℕ, ∃(r:ℕ) (v:Fin r→ Shape3),
   (∀i,v i∈slab3 (6*A*n) (6*W*n)) ∧
   LinearIndependent K (fun i=>ψ (monomial (v i) 1)) ∧
   9*(2*d*W^2+j*W*(4*A-3*W))*n^2≤2*r+C*(n+1):=by
 obtain⟨C,hC⟩:=slab3_estimate A W d j hw ha
 refine⟨C,fun n=> ?_⟩
 obtain⟨r,v,hv,hi,hr⟩:=slabChoose ψ (6*A*n) (6*W*n)
 refine⟨r,v,hv,hi,hC n r ?_⟩
 rw[←hr]
 exact slabRank hp hF hd hj _ _
end Aster71.Plane.BM18
end
end
section
/-! Lift the independent three-axis columns into the original four-axis roof. -/
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Plane.BM18
open Finset Module MvPolynomial Banner Contact
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}
 {f:Polynomial Φ} [Fact (Irreducible f)]
 {ψ:MvPolynomial (Fin 3) (RootBase E f) →ₐ[RootBase E f] AdjoinRoot f}
 {F:MvPolynomial (Fin 3) (RootBase E f)}
 {A W d j a w:ℕ}
private def inject3(x:Shape3):Shape:=Finsupp.equivFunOnFinite.symm ![x 0,x 1,x 2,0]
private theorem image3(hψ:∀i,ψ (MvPolynomial.X i)=algebraMap Φ (AdjoinRoot f) (first φ i))(x:Shape3):
  ψ (monomial x 1)=algebraMap Φ (AdjoinRoot f) (φ (monomial (inject3 x) 1)):=by
 rw[monomial_eq,monomial_eq,Finsupp.prod_fintype _ _ (fun i=>pow_zero _),
   Finsupp.prod_fintype _ _ (fun i=>pow_zero _)]
 simp only[map_one,one_mul,map_prod,map_pow,hψ]
 simp only[Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
 change _=_*(_*(_*(_^0)))
 rw[pow_zero,mul_one]
 rfl
private theorem member3{x:Shape3}(hx:x∈slab3 a w):
  φ (monomial (inject3 x) 1)∈tailView φ a w (w+1):=by
 refine⟨monomial (inject3 x) 1,?_,rfl⟩
 apply(monomial_mem_restrictSupport _).mpr
 left
 apply strip_mem.mpr
 rw[deg_eq,ord_eq,tail_eq]
 obtain⟨hd,hw⟩:=slab3_iff.mp hx
 rw[(summary3 x).1] at hd
 rw[(summary3 x).2] at hw
 change x 0+x 1+x 2+0≤a∧x 1+2*x 2+3*0≤w∧2*x 2+3*0<w+1
 omega
theorem three
  (hψ:∀i,ψ (MvPolynomial.X i)=algebraMap Φ (AdjoinRoot f) (first φ i))
  (hF:F≠0)(hp:∀P,ψ P=0↔F∣P)
  (hd:d≤F.totalDegree)(hj:j≤weightedTotalDegree Fin.val F)
  (hw:0<W)(ha:W<A):
  ∃C:ℕ, ∀n:ℕ, ∃(r:ℕ) (v:Fin r→Φ),
   (∀i,v i∈Banner.tailView φ (6*A*n) (6*W*n) (6*W*n+1)) ∧
   LinearIndependent (RootBase E f) (fun i=>algebraMap Φ (AdjoinRoot f) (v i)) ∧
   9*(2*d*W^2+j*W*(4*A-3*W))*n^2≤2*r+C*(n+1):=by
 obtain⟨C,hC⟩:=slabGrowth hp hF hd hj hw ha
 refine⟨C,fun n=> ?_⟩
 obtain⟨r,v,hv,hi,hr⟩:=hC n
 refine⟨r,fun i=>φ (monomial (inject3 (v i)) 1),fun i=>member3 (hv i),?_,hr⟩
 simp only[image3 hψ] at hi
 exact hi
end Aster71.Plane.BM18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Banner.Brunn18
theorem cubic_estimate{X₀ Y₀ n C D T V z:ℕ}(hn:0<n)
  (hX:X₀*n^3≤T+C*n^2)(hY:V≤Y₀*n^2+D*n)(hz:z*T^2≤V^3):
  (z*X₀^2)*n^6≤(Y₀^3)*n^6+(z*(2*X₀*C)+3*Y₀^2*D+3*Y₀*D^2+D^3)*n^5:=by
 have ht:X₀^2*n^6≤T^2+2*X₀*C*n^5:=by
  by_cases hx:X₀*n^3≤T
  · exact(show X₀^2*n^6≤T^2 from by
     convert Nat.pow_le_pow_left hx 2 using 1;ring).trans (Nat.le_add_right _ _)
  have h₁:=Nat.mul_le_mul_right (X₀*n^3+T) hX
  have h₂:=Nat.mul_le_mul_left (C*n^2) (show X₀*n^3+T≤2*(X₀*n^3) by omega)
  nlinarith only[h₁,h₂]
 have hv:V^3≤Y₀^3*n^6+(3*Y₀^2*D+3*Y₀*D^2+D^3)*n^5:=by
  have hu:=Nat.pow_le_pow_left hY 3
  have h₁:=Nat.mul_le_mul_left (3*Y₀*D^2) (Nat.pow_le_pow_right hn (by decide:4≤5))
  have h₂:=Nat.mul_le_mul_left (D^3) (Nat.pow_le_pow_right hn (by decide:3≤5))
  nlinarith only[hu,h₁,h₂]
 nlinarith only[hz,Nat.mul_le_mul_left z ht,hv]
theorem cubic_limit{X₀ Y₀ C D z:ℕ}
  (h:∀n:ℕ,0<n→ ∃T V:ℕ,
   X₀*n^3≤T+C*n^2∧V≤Y₀*n^2+D*n∧z*T^2≤V^3):
  z*X₀^2≤Y₀^3:=by
 let L:=z*(2*X₀*C)+3*Y₀^2*D+3*Y₀*D^2+D^3
 let n:=L+1
 have hn:0<n:=Nat.succ_pos _
 obtain⟨T,V,ht,hv,hh⟩:=h n hn
 have h₀:z*X₀^2*n^6≤Y₀^3*n^6+L*n^5:=cubic_estimate hn ht hv hh
 by_contra! hs
 have h₁:=(Nat.mul_le_mul_right (n^6) (show Y₀^3+1≤z*X₀^2 by omega)).trans h₀
 have h₂:=Nat.mul_lt_mul_of_pos_right (show L<n from Nat.lt_succ_self _) (pow_pos hn 5)
 nlinarith only[h₁,h₂]
end Aster71.Banner.Brunn18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Banner.Brunn18
theorem scale_input{T X₀ C n c:ℕ}(hn:0<n)
  (h:X₀*(n+c)^3≤T+C*(n+c+1)^2):
  X₀*n^3≤T+C*(c+2)^2*n^2:=by
 have hc:n+c+1≤(c+2)*n:=by nlinarith
 refine(Nat.mul_le_mul_left X₀ (Nat.pow_le_pow_left (Nat.le_add_right n c) 3)).trans (h.trans ?_)
 rw[Nat.mul_assoc C,←mul_pow]
 exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc 2)) _
theorem scale_output{Y₀ J U R T C D n c r m:ℕ}(hn:0<n)
  (hY:2*U≤2*T+Y₀*(n+c)^2+C*(n+c+1))
  (hJ:J*n^2≤2*r+D*(n+1))(hR:R+m*r≤U):
  2*(R-T)≤(Y₀-m*J)*n^2+(Y₀*(2*c+c^2)+C*(c+2)+m*D*2)*n:=by
 have hc:n+c+1≤(c+2)*n:=by nlinarith
 have hw:(n+c)^2≤n^2+(2*c+c^2)*n:=by nlinarith [Nat.mul_le_mul_left (c^2) hn]
 have hc':n+1≤2*n:=by omega
 have hm:Y₀≤Y₀-m*J+m*J:=by omega
 by_cases h:R≤T
 · simp[Nat.sub_eq_zero_of_le h]
 rw[Nat.mul_sub,Nat.sub_le_iff_le_add]
 nlinarith only[hY,Nat.mul_le_mul_left m hJ,hR,Nat.mul_le_mul_left C hc,
  Nat.mul_le_mul_left Y₀ hw,Nat.mul_le_mul_left (m*D) hc',Nat.mul_le_mul_right (n^2) hm]
theorem scale_join{X₀ Y₀ U R T J C D m n c r z:ℕ}(hn:0<n)
  (hx:X₀*(n+c)^3≤T+C*(n+c+1)^2)
  (hy:2*U≤2*T+Y₀*(n+c)^2+C*(n+c+1))
  (hj:J*n^2≤2*r+D*(n+1))(hr:R+m*r≤U)
  (hz:27*z*T^2≤(R-T)^3):
  ∃P V:ℕ,X₀*n^3≤P+C*(c+2)^2*n^2 ∧
   V≤(Y₀-m*J)*n^2+(Y₀*(2*c+c^2)+C*(c+2)+m*D*2)*n∧216*z*P^2≤V^3:=
 ⟨T,2*(R-T),scale_input hn hx,scale_output hn hy hj hr,by
  rw[mul_pow];nlinarith only[hz]⟩
end Aster71.Banner.Brunn18
end
end
section
/-! A three-dimensional product-rank inequality at a smooth chart point. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Brunn18
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Layers BM
open scoped Classical Pointwise
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
local notation "A₄" => MvPolynomial (Fin 4) E
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}{x:Fin 4→E}
 {S T U:Submodule E Φ}
/-- Pull a finite space of regular functions back into the coordinate ring. -/
theorem pull{V:Type} [AddCommGroup V][Module E V](ι:V →ₗ[E] Φ)
  (hi:Function.Injective ι)(W:Submodule E Φ)[Module.Finite E W]
  (hW:∀w∈W, ∃z,ι z=w):
  Module.Finite E (W.comap ι)∧finrank E (W.comap ι)=finrank E W:=by
 let f:(W.comap ι) →ₗ[E] W:=
  (ι.domRestrict (W.comap ι)).codRestrict W fun z=>z.property
 have hf:Function.Bijective f:=by
  constructor
  · exact fun x y h=>Subtype.ext (hi (congrArg Subtype.val h))
  · intro w
    obtain⟨z,hz⟩:=hW w w.property
    exact⟨⟨z,show ι z∈W from hz.symm ▸ w.property⟩,Subtype.ext hz⟩
 exact⟨Module.Finite.of_injective f hf.1,(LinearEquiv.ofBijective f hf).finrank_eq⟩
theorem three(hp:principal φ H)(hx:eval x H=0)(hs:eval x (pderiv 3 H)≠0)
  [Module.Finite E S][Module.Finite E T][Module.Finite E U]
  (hS:S≠⊥)(hT:T≠⊥)
  (hSr:∀f∈S,∃p,φ p=f)(hTr:∀f∈T,∃p,φ p=f)(hUr:∀f∈U,∃p,φ p=f)
  (hm:∀f∈S,∀g∈T,∀p,p.totalDegree≤3→idx p≤3→f*g*φ p∈U):
  27*finrank E S*(finrank E T)^2≤(finrank E U-finrank E T)^3:=by
 let P:=Ideal.span {H}
 have hz (p:A₄):φ p=0↔p∈P:=(hp p).trans Ideal.mem_span_singleton.symm
 have hprime:Prime H:=by
  rw[←Ideal.span_singleton_prime (show H≠0 by intro h;simp[h] at hs)]
  have he:P=RingHom.ker φ.toRingHom:=by ext p;exact(hz p).symm
  change P.IsPrime
  rw[he]
  exact RingHom.ker_isPrime _
 let q:=Ideal.Quotient.liftₐ P φ fun p h=>(hz p).mpr h
 have hq:Function.Injective q:=by
  refine(injective_iff_map_eq_zero q).mpr ?_
  intro z
  obtain⟨p,rfl⟩:=Ideal.Quotient.mk_surjective z
  exact fun h=>Ideal.Quotient.eq_zero_iff_mem.mpr ((hz p).mp h)
 have hs' (W:Submodule E Φ) [Module.Finite E W] (hr:∀f∈W,∃p,φ p=f):
   Module.Finite E (W.comap q.toLinearMap) ∧
    finrank E (W.comap q.toLinearMap)=finrank E W:=by
  apply pull _ hq
  intro f hf
  obtain⟨p,rfl⟩:=hr _ hf
  exact⟨Ideal.Quotient.mk P p,rfl⟩
 obtain⟨h₁,e₁⟩:=hs' S hSr
 obtain⟨h₂,e₂⟩:=hs' T hTr
 obtain⟨h₃,e₃⟩:=hs' U hUr
 have ht (W:Submodule E Φ) [Module.Finite E W] (hw:W≠⊥):0<finrank E W:=
  Nat.pos_of_ne_zero fun he=>hw (Submodule.finrank_eq_zero.mp he)
 have hB:=(marked hprime hx hs).product (D:=U.comap q.toLinearMap)
  (show 0<finrank E (T.comap q.toLinearMap) by rw[e₂];exact ht T hT)
  (show 0<finrank E (S.comap q.toLinearMap) by rw[e₁];exact ht S hS)
 have hF:∀u∈T.comap q.toLinearMap,∀v∈S.comap q.toLinearMap,∀a:Grid,
   Cube 3 2 a→u*v*boxTerm P x a∈U.comap q.toLinearMap:=by
  intro u hu v hv a ha
  have hp':=flat_mem.mp (flat_standard.cube x ha)
  change q (u*v*boxTerm P x a)∈U
  rw[map_mul,map_mul,mul_comm (q u)]
  exact hm _ hv _ hu _ hp'.1 hp'.2
 specialize hB hF
 rw[e₁,e₂,e₃] at hB
 have hr:finrank E T≤finrank E U:=by
  by_contra! hh
  have hneg:((finrank E U:ℚ)-finrank E T)^3<0:=by
   have hw:=sub_neg.mpr (show(finrank E U:ℚ)<finrank E T from by exact_mod_cast hh)
   rw[pow_succ]
   exact mul_neg_of_pos_of_neg (sq_pos_of_neg hw) hw
  exact hneg.not_ge (le_trans (by positivity) hB)
 rw[←Nat.cast_sub hr,mul_right_comm] at hB
 exact_mod_cast hB
end Aster71.Banner.Brunn18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Brunn18
open Polynomial Finset Module Divisor18
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {N l k m i d:ℕ}{f g:Φ[X]}{S T U Q R:Submodule E Φ}
 {V:Submodule E Φ[X]}
open Census Koala73.Geometry Koala73.Loom
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}{a w a' w' b u r:ℕ}
theorem denom(hφ:Fractions φ.toRingHom)(f:Φ[X])(s:Finset ℕ):
  ∃z:Φ,z≠0∧ ∃d:ℕ,z∈face φ d d∧ ∀i∈s,f.coeff i*z∈face φ d d:=by
 induction s using Finset.induction_on with
 | empty=>exact⟨1,one_ne_zero,0,by simpa only[map_one] using (boxed (φ:=φ) (H:=1) (a:=0) (w:=0) (by simp) (by simp[idx,MvPolynomial.weightedTotalDegree])),by simp⟩
 | @insert k s hk ih=>
  obtain⟨z,hz,d,hzd,hd⟩:=ih
  obtain⟨P,R,hR,hP⟩:=hφ (f.coeff k)
  change φ R≠0 at hR
  change φ P=f.coeff k*φ R at hP
  let c:=P.totalDegree+R.totalDegree+idx P+idx R
  have hs:φ R∈face φ c c:=boxed (by unfold c;omega) (by unfold c;omega)
  have ht:φ P∈face φ c c:=boxed (by unfold c;omega) (by unfold c;omega)
  refine⟨z*φ R,mul_ne_zero hz hR,d+c,face_mult _ hzd _ hs,?_⟩
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl | hi
  · rw[mul_left_comm,←hP];exact face_mult _ hzd _ ht
  rw[←mul_assoc]
  exact face_mult _ (hd i hi) _ hs
theorem payDenom(hφ:Fractions φ.toRingHom)(f:Φ[X]):
  ∃z:Φ,z≠0∧ ∃d:ℕ,Within (face φ d d) (f*C z):=by
 obtain⟨z,hz,d,_,h⟩:=denom hφ f f.support
 refine⟨z,hz,d,?_⟩
 intro n
 rw[coeff_mul_C]
 by_cases hn:n∈f.support
 · exact h n hn
 simp[notMem_support_iff.mp hn]
end Aster71.Banner.Brunn18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Brunn18
open Polynomial Finset Module Divisor18
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {N l k m i d:ℕ}{f g:Φ[X]}{S T U Q R:Submodule E Φ}
 {V:Submodule E Φ[X]}
theorem leader_narrow[Module.Finite E Q][Module.Finite E V](hf:k<f.natDegree)
  (hl:∀P∈V,Polynomial.natDegree P≤l)
  (hd:∀P∈V,f∣P)
  (hQ:∀P:Φ[X],P∈V→ ∀n,P.coeff n∈Q):
  finrank E V≤(l-k)*finrank E (leader Q f):=by
 let W:=leader Q f
 have hw:W≤Q:=leader_le
 obtain⟨S,hs⟩:=W.exists_isCompl
 let U:=S⊓Q
 have huv:U≤Q:=inf_le_right
 have hu:Disjoint W U:=hs.disjoint.mono_right inf_le_left
 have hsup:W⊔U=Q:=by
  unfold U
  rw[←sup_inf_assoc_of_le _ hw,hs.sup_eq_top,top_inf_eq]
 letI:Module.Finite E W:=Submodule.finiteDimensional_of_le hw
 letI:Module.Finite E U:=Submodule.finiteDimensional_of_le huv
 have he:=Submodule.finrank_sup_add_finrank_inf_eq W U
 rw[hsup,hu.eq_bot,finrank_bot,add_zero] at he
 have h:=Divisor18.bound huv f hf (fun P hp=>separate hu P hp huv) hl hd hQ
 rwa[he,Nat.add_sub_cancel] at h
end Aster71.Banner.Brunn18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Brunn18
open Polynomial Finset Module Divisor18
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {N l k m i d:ℕ}{f g:Φ[X]}{S T U Q R:Submodule E Φ}
 {V:Submodule E Φ[X]}
open Census Koala73.Geometry Koala73.Loom
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}{a w a' w' b u r:ℕ}
variable{x:Fin 4→E}{A W j n c:ℕ}
abbrev rows(φ:MvPolynomial (Fin 4) E →ₐ[E] Φ) (f:Φ[X]) (a w:ℕ):=
 finrank E (leader (face φ a w) f)
instance finite_leader [Module.Finite E Q]:Module.Finite E (leader Q f):=
 Submodule.finiteDimensional_of_le leader_le
theorem rows_mul(hp:principal φ H)(hx:MvPolynomial.eval x H=0)
  (hs:MvPolynomial.eval x (MvPolynomial.pderiv 3 H)≠0):
  27*rows φ f a w*size φ b u^2 ≤
   (rows φ f (b+(a+3)) (u+(w+3))-size φ b u)^3:=by
 by_cases hz:leader (face φ a w) f= ⊥
 · have hzero:rows φ f a w=0:=by unfold rows;rw[hz,finrank_bot]
   rw[hzero,mul_zero,zero_mul]
   exact Nat.zero_le _
 apply three hp hx hs hz face_ne
 · intro y hy
   obtain⟨P,h,_⟩:=open_face (leader_le hy)
   exact⟨P,h⟩
 · intro y hy
   obtain⟨P,h,_⟩:=open_face hy
   exact⟨P,h⟩
 · intro y hy
   obtain⟨P,h,_⟩:=open_face (leader_le hy)
   exact⟨P,h⟩
 intro y hy z hz' P hd hw
 have h₁:=leader_product face_mult hy hz'
 have h₂:=leader_product face_mult h₁ (boxed (φ:=φ) hd hw)
 rwa[Nat.add_comm a b,Nat.add_assoc,Nat.add_comm w u,Nat.add_assoc u] at h₂
end Aster71.Banner.Brunn18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Brunn18
open Polynomial Finset Module Divisor18
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {N l k m i d:ℕ}{f g:Φ[X]}{S T U Q R:Submodule E Φ}
 {V:Submodule E Φ[X]}
open Census Koala73.Geometry Koala73.Loom
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}{a w a' w' b u r:ℕ}
open Plane.BM18
variable{x:Fin 4→E}{A W j n c:ℕ}
theorem Stretch.mono(hq:Q≤U)(hs:Stretch Q f r):Stretch U f r:=by
 obtain⟨ι,hι,P,hc,hp,hv⟩:=hs
 exact⟨ι,hι,P,hc,hp,fun i j=>hq (hv i j)⟩
theorem spaceShift(hw:0<W)(hc:c=d*m):
  d*m+6*W*n≤6*W*(n+c)+a:=by
 have hh:=Nat.le_mul_of_pos_left c (show 0<6*W by omega)
 rw[Nat.mul_add]
 omega
theorem stretchLoss[hI:Fact (Irreducible f)]{z:Φ}(hz:z≠0)
  (hz':Within (face φ c c) (f*C z))(hW:0<W)(hA:W<A)
  (ht:Transcendental E (AdjoinRoot.root f))
  {v:Fin r→Φ}(hv:∀i,v i∈face φ (6*A*n) (6*W*n))
  (hi:LinearIndependent (RootBase E f) (fun i=>algebraMap Φ (AdjoinRoot f) (v i))):
  rows φ (f^m) (6*A*(n+c*m)+a) (6*W*(n+c*m)+w)+m*r ≤
   size φ (6*A*(n+c*m)+a) (6*W*(n+c*m)+w):=by
 have hi':=stretchPow hz hI.out.ne_zero hz' (stretchRoot ht hi hv) m
 exact(hi'.mono (face_mono (spaceShift (hW.trans hA) rfl) (spaceShift hW rfl))).bound
def gain(d j A W:ℕ):=9*(2*d*W^2+j*W*(4*A-3*W))
def Limit(b u d j m a w r:ℕ):Prop:=
 ∀A W:ℕ,0<W→ W<A →
  216*r*volume b u A W^2≤(slope b u A W (a+3) (w+3)-m*gain d j A W)^3
end Aster71.Banner.Brunn18
end
end
section
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000
noncomputable section
namespace Aster71.Banner.Brunn18
def cutW(u w m:ℕ):=max 1 (u*(u*(w+3)-6*m))
def cutA(b u a w m:ℕ):=
 max (cutW u w m+1) (u^2*(a+3)+6*b*m-17*u*m)
def rawCut(b u a w m d j:ℕ):=
 let A:=cutA b u a w m
 let W:=cutW u w m
 (slope b u A W (a+3) (w+3)-m*gain d j A W)^3/(216*volume b u A W^2)
def cut(b u a w m:ℕ):=
 max (rawCut b u a w m 5 2) (rawCut b u a w m 2 4)
theorem Limit.cost{b u a w m d j r:ℕ}(h:Limit b u d j m a w r)(hu:0<u):
  r≤rawCut b u a w m d j:=by
 let W:=cutW u w m
 let A:=cutA b u a w m
 have hw:0<W:=lt_of_lt_of_le (by decide:0<1) (le_max_left _ _)
 have ha:W<A:=Nat.lt_of_succ_le (le_max_left _ _)
 have h₁:11*u*W^3<18*u*A*W^2:=by
  rw[pow_succ W 2]
  have hx:=Nat.mul_lt_mul_of_pos_right ha (show 0<11*u*W^2 by positivity)
  have hy:=Nat.mul_le_mul_right (u*A*W^2) (by decide:11≤18)
  nlinarith only[hx,hy]
 have hv:0<volume b u A W:=Nat.sub_pos_of_lt (h₁.trans_le (Nat.le_add_right _ _))
 apply(Nat.le_div_iff_mul_le (show 0<216*volume b u A W^2 by positivity)).mpr
 convert h A W hw ha using 1
 ring
end Aster71.Banner.Brunn18
end
end
