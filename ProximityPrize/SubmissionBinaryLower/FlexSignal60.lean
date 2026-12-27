import ProximityPrize.SubmissionBinaryLower.BlockDarbouxVertContradiction51
import ProximityPrize.SubmissionBinaryLower.FlexLowSingle60
set_option Elab.async false

set_option linter.all false
section UnitFlexOutside60
section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1050000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL: Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Field44
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
variable {ix c:ℕ}
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open B6430Wall1R Projective47
local notation "ordK("x","P")" => rootMultiplicity x (μ P)
open AbForce48
variable {s:KerD45Syzygy D} {r U:K[X]}
namespace Clip
variable {f:Twin s} (m:Clip f T r U)
section
theorem lowMarkerPay60 (rn:r≠0) (i:I) (hx:¬token D (some (point i))=1)
  (cl:T.eval (BinaryIRSProfile.domain i)≠0) (mark:markFour51 D i):
  (if (X-C (BinaryIRSProfile.domain i))^3∣D.gj 1 then 4 else 1)≤4*ordK(point i,r)+ordK(point i,m.q):=by
  have dn:zmap (point i) T≠0:=by
   rw[zapply,point,eval_map_apply]
   exact (_root_.map_ne_zero_iff ι (ι).injective).mpr cl
  by_cases xr:zmap (point i) r=0
  ·have hr:μ r≠0:=(_root_.map_ne_zero_iff μ (Polynomial.map_injective ι (ι).injective)).mpr rn
   have p:0<ordK(point i,r):=(rootMultiplicity_pos hr).mpr xr
   split<;>omega
  rw[←m.ord_eq _ (m.support _ xr dn)]
  have d0:(delta s).derivative=0:=by rw[←f.dd,derivative_square]
  let j:=if (X-C (BinaryIRSProfile.domain i))^3∣D.gj 1 then 4 else 1
  have w:(X-C (BinaryIRSProfile.domain i))^j∣OpSite s f.κ:=by
   unfold j
   split
   ·rename_i mid
    exact (pow_dvd_pow _ (by decide:4≤4)).trans (Twin.m4LowOp
     (D.gj 2) (D.gj 1) (D.gj 0) (delta s) s.R Ndom f.κ
      _ (D.y i) f.mh d0 (locator_root i) (dvd_mul_of_dvd_left mid _) ((pow_dvd_pow _ (by decide:3≤4)).trans mark.2))
   rw[pow_one]
   exact Twin.m4Base54 (D.gj 2) (D.gj 1) (D.gj 0) (delta s) s.R Ndom f.κ
    _ (D.y i) f.mh d0 (locator_root i) mark.1 mark.2
  have n:zmap (point i) (loc (highPlaneSites s))≠0:=miss_loc (A:=highPlaneSites s) hx
   (fun j p=>(Finset.mem_filter.mp p).2)
  have cp:IsCoprime (X-C (point i)) (μ (loc (highPlaneSites s))):=anchor_ne' _ n
  have e:(X-C (point i))^j∣μ (OpSite s f.κ):=by
   simpa only [map_pow,map_sub,coe_mapRingHom,map_X,map_C,point] using map_dvd μ w
  rw[f.oe,map_mul,map_pow] at e
  have nz:μ (f.E*f.C0^2)≠0:=
    (_root_.map_ne_zero_iff μ (Polynomial.map_injective ι (ι).injective)).mpr
     (mul_ne_zero f.en (pow_ne_zero _ f.cn))
  refine le_trans ?_ (Nat.le_add_left _ _)
  apply (le_rootMultiplicity_iff nz).mpr
  rw[map_mul]
  exact dvd_mul_of_dvd_left ((cp.pow_left.pow_right).dvd_of_dvd_mul_left e) _
end
end Clip
namespace Survey
variable {b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
theorem markGrid60:
  (∑x∈(places t.W).filter (fun x=>token D x=1),t.excess60 x)=
  ∑i∈nativeHighSites D,t.excess60 (some (point i)):=by
  rw[Finset.sum_filter,Field44.on_grid t.inc _ (by simp[token])
   (fun x n=>by simp[token,off_marks D n]),←Finset.sum_filter]
  have e:Finset.univ.filter (fun i:I=>token D (some (point i))=1)=nativeHighSites D:=by
   ext i
   simp only[token,marks_eq,badge,nativeHighSites,Finset.mem_filter]
   split_ifs<;>simp[*]
  rw[e]
include NL in
theorem markedSum60 (clear:∀j:I,2≤ D.k j→ T.eval (BinaryIRSProfile.domain j)≠0) (f:Twin s):
  (∑x∈(places t.W).filter (fun x=>token D x=1),t.excess60 x)≤
  tag60 t.tier.e*((tags47 D).card:ℝ)+Twin.unit60 t.tier.e*(((∑i∈nativeHighSites D,rootMultiplicity (BinaryIRSProfile.domain i) (f.E*f.C0^2):ℕ):ℝ)
   -11*D.n3)+(if t.tier.e=14 then 37 else 37)*D.n3:=by
  rw[t.markGrid60]
  have b:=Finset.sum_le_sum (s:=nativeHighSites D) fun i hi=>t.singleNet60 NL clear f i (Finset.mem_filter.mp hi).2
  simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,high_mass,←Nat.cast_sum] at b
  have p:=hit_mass (nativeHighSites D) (tags47 D)
  exact b.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left p (tag60nn t.tier.high)) le_rfl) le_rfl)
end Survey
end Field44
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end EarlierProof

section
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6401ContactKerD B6407Prefix Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
/-- Count only the common vertical part paid for by the leading coefficient.
The cost is zero in both neighboring degrees. -/
def leadCost68 (e:ℕ) (B:BiPoly L):ℝ:=
 if e=14 then ((B.coeff 14).rootMultiplicity 0:ℝ)/(100000/441009) else 0
theorem leadCost68_nonneg (e:ℕ) (B:BiPoly L):0≤leadCost68 e B:=by
 unfold leadCost68
 split<;>positivity
namespace Outside
variable {h B:L[X][X]} {e c v t:ℕ} {P Q:I→ L[X]}
section
theorem trialIdle73 [Infinite L] (y:L) (hd:h.natDegree=4):
  ∃w,Trial h 4 P Q (fun i=>if (P i).eval 0=y*(Q i).eval 0 then 1 else 0) w:=by
  let f:=fun a:L=>C y+C a*X
  have inj:Function.Injective f:=by
   intro a b e
   change C y+C a*X=C y+C b*X at e
   exact C_injective (mul_right_cancel₀ X_ne_zero (add_left_cancel e))
  have nh:h≠0:=by intro e;simp[e] at hd
  have ex:∃a:L,h.eval (f a)≠0:=by
   by_contra! ng
   apply Set.infinite_range_of_injective inj
   exact h.roots.finite_toSet.subset (by rintro _ ⟨a,rfl⟩;exact (mem_roots nh).mpr (ng a))
  obtain ⟨a,ne⟩:=ex
  have hn:form h 4 (f a) 1≠0:=by rwa[form_one _ _ _ hd.le]
  exact ⟨_,Or.inr ⟨f a,hn,le_rfl,fun i=>by simp[f]⟩⟩
theorem paidIdle73 [Fintype I] [Infinite L] {z:ℝ} (pos:0< Fintype.card I)
  (ee:e=14) (y:L) (tt:t=0) (pv:0<v) (ze:z=zFlex60 e) (lo:13≤ e) (hi:e≤15) (hd:(C (X^c)*h).natDegree=4) (bd:B.natDegree≤ e)
  (rn:resultant (C (X^c)*h) B 4 e ≠0) (hn:h.map (evalRingHom 0)≠0)
  (vp:0< v→ B.map (evalRingHom 0)≠0) (qn:∀i,Q i≠0)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (fn:∀i,form (C (X^c)*h) 4 (P i) (Q i)≠0)
  (raw:∀i,X^(3*rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))+2*v) ∣
   X^(2*t)*form B e (P i) (Q i)):
  let n:ℝ:=Fintype.card I
  let a:=fun i=>rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))
  let M:=capV a (fun _=>0) v
  let hits:=fun i=>if (P i).eval 0=y*(Q i).eval 0 then (1:ℕ) else 0
  6*(z/n)*(∑i,(a i:ℝ))+recovery60 e*v-
   rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)-3*(z/n)^2*(∑i,∑j,kernel P Q M i j)
    +20/n*(∑i,(hits i:ℝ))≤(if e=13 then 20 else if e=14 then 21 else 27)*(c:ℝ)+19*t+leadCost68 e B:=by
  subst t z
  intro n a M hits
  let b:=fun i=>rootMultiplicity 0 (form h 4 (P i) (Q i))
  have eq (i:I):a i=b i+c:=(charge h _ _ _ _ (fn i)).2
  let V:=3*c+2*v
  have vf:0<V:=by unfold V;omega
  have fn0:=vp pv
  have rn0:resultant h B 4 e≠0:=by
   rw[resultant_C_mul_left] at rn
   exact right_ne_zero_of_mul rn
  have re:Repair h B e P Q b (fun _=>0) 0 V 0 0:=by
   refine ⟨Or.inl (fun _=>rfl),?_,bd,rn0,Or.inl hn,fun _=>⟨rfl,fn0⟩,
    qn,pq,fun i=>(charge _ _ _ _ _ (fn i)).1,fun i=>rfl,?_,fun a=>by omega⟩
   ·have f:h≠0:=by intro z;rw[z,Polynomial.map_zero] at hn;contradiction
    rw[natDegree_mul (C_ne_zero.mpr (pow_ne_zero c X_ne_zero)) f,natDegree_C,zero_add] at hd
    exact hd
   intro i
   have g:=raw i
   rw[mul_zero,pow_zero,one_mul] at g
   rw[show 3*b i+V=3*a i+2*v by rw[eq];unfold V;omega]
   exact g
  have cap (i:I):3*b i+V+0*0≤ M i:=by
   change _≤3*a i+2*v+2*0
   rw[eq];unfold V;omega
  have data:Inputs h B 4 e P Q b (demand b (fun _=>0) V 0) M:=by
   simpa only [pow_zero,C_1,one_mul] using re.inputs cap
  have hs:Seal h B 4 e P Q b (demand b (fun _=>0) V 0):=by
   intro i
   refine ⟨B,bd,by simp,rfl,fun _=>rfl,fun j _=>?_⟩
   rw[show 2*b j+demand b (fun _=>0) V 0 j=3*b j+V by unfold demand;omega]
   exact re.raw j
  have hh:h.natDegree=4:=by
   rw[natDegree_mul (C_ne_zero.mpr (pow_ne_zero c X_ne_zero))
    (show h≠0 by intro e;rw[e,Polynomial.map_zero] at hn;contradiction),natDegree_C,zero_add] at hd
   exact hd
  obtain ⟨w,tr⟩:=trialIdle73 (P:=P) (Q:=Q) y hh
  have tiny (i:I):hits i≤1:=by unfold hits;split<;>decide
  have fit (i:I):hits i≤M i:=by have:=cap i;have:=tiny i;omega
  obtain ⟨R,T,H,U,rp,_,_,_,hr,_,_,uo,vol,bd'⟩:=data.flexPos60 (fun i=>by have:=cap i;omega)
    fit tr (c:=0) (V:=V) (fun i=>by simp[demand]) ⟨fn0,hs⟩ (1/5) (by norm_num)
  have np:0<n:=by unfold n;exact_mod_cast pos
  have q:=bd' (zFlex60 e/n) ((if e=13 then 7/13 else 5/8)*V)
  rw [show zFlex60 e/n*(Fintype.card I:ℝ)=zFlex60 e from div_mul_cancel₀ _ np.ne'] at q
  have cost:rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)=
      rootMultiplicity 0 (resultant h B 4 e)+c*e:=by
   rw[resultant_C_mul_left,←pow_mul,mul_comm]
   simpa using rootMultiplicity_mul_X_sub_C_pow (a:=(0:L)) (n:=c*e) rn0
  have te:(∑i,(a i:ℝ))=(∑i,(b i:ℝ))+n*c:=by
    simp only[eq,Nat.cast_add,Finset.sum_add_distrib,Finset.sum_const,
     Finset.card_univ,nsmul_eq_mul,n]
  rw [cost,te,mul_add,←mul_assoc (6*_) n,mul_assoc 6 _ n,div_mul_cancel₀ _ np.ne']
  have vp0:0≤(V:ℝ):=Nat.cast_nonneg _
  have ve:(V:ℝ)=3*c+2*(v:ℝ):=by unfold V;push_cast;rfl
  have cost0:=leadCost68_nonneg e B
  have vg:(1:ℝ)≤v:=by exact_mod_cast pv
  have r2:=mul_le_mul_of_nonneg_right (show (2:ℝ)≤V by linarith only[ve,vg,Nat.cast_nonneg (α:=ℝ) c]) rp
  have mass:(∑i,(hits i:ℝ))≤n:=by
   simpa [n] using Finset.sum_le_sum (s:=Finset.univ) (fun i _=>show (hits i:ℝ)≤1 by exact_mod_cast tiny i)
  have hm:1/n*(∑i,(hits i:ℝ))≤1:=by field_simp;exact mass
  subst e
  norm_num[recovery60,zFlex60] at vol q ⊢
  rw[show 4377/500/n=4377/500*(1/n) by ring] at q ⊢
  rw[show 20/n=20*(1/n) by ring]
  linarith only[q,ve,mul_le_mul_of_nonneg_left vol vp0,mul_nonneg vp0 rp,
    Nat.cast_nonneg (α:=ℝ) c,vg,cost0,hr,rp,r2,mul_le_mul_of_nonneg_left uo vp0,hm]
theorem improved71 [Fintype I] [Infinite L] {z:ℝ} (pos:0< Fintype.card I)
  (ee:e=13∨e=14) (tt:t=0) (pv:0<v) (ze:z=zFlex60 e) (lo:13≤ e) (hi:e≤15) (hd:(C (X^c)*h).natDegree=4) (bd:B.natDegree≤ e)
  (rn:resultant (C (X^c)*h) B 4 e ≠0) (hn:h.map (evalRingHom 0)≠0)
  (vp:0< v→ B.map (evalRingHom 0)≠0) (qn:∀i,Q i≠0)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (fn:∀i,form (C (X^c)*h) 4 (P i) (Q i)≠0)
  (raw:∀i,X^(3*rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))+2*v) ∣
   X^(2*t)*form B e (P i) (Q i)):
  let n:ℝ:=Fintype.card I
  let a:=fun i=>rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))
  let M:=capV a (fun _=>0) v
  6*(z/n)*(∑i,(a i:ℝ))+recovery60 e*v-
   rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)-3*(z/n)^2*(∑i,∑j,kernel P Q M i j)
    +(if e=13 then 29/2 else if e=14∧t=0 then 12 else 0)*(v:ℝ)≤(if e=13 then 19 else if e=14 then 14 else 27)*(c:ℝ)+19*t+leadCost68 e B:=by
  subst t z
  intro n a M
  let b:=fun i=>rootMultiplicity 0 (form h 4 (P i) (Q i))
  have eq (i:I):a i=b i+c:=(charge h _ _ _ _ (fn i)).2
  let V:=3*c+2*v
  have vf:0<V:=by unfold V;omega
  have fn0:=vp pv
  have rn0:resultant h B 4 e≠0:=by
   rw[resultant_C_mul_left] at rn
   exact right_ne_zero_of_mul rn
  have re:Repair h B e P Q b (fun _=>0) 0 V 0 0:=by
   refine ⟨Or.inl (fun _=>rfl),?_,bd,rn0,Or.inl hn,fun _=>⟨rfl,fn0⟩,
    qn,pq,fun i=>(charge _ _ _ _ _ (fn i)).1,fun i=>rfl,?_,fun a=>by omega⟩
   ·have f:h≠0:=by intro z;rw[z,Polynomial.map_zero] at hn;contradiction
    rw[natDegree_mul (C_ne_zero.mpr (pow_ne_zero c X_ne_zero)) f,natDegree_C,zero_add] at hd
    exact hd
   intro i
   have g:=raw i
   rw[mul_zero,pow_zero,one_mul] at g
   rw[show 3*b i+V=3*a i+2*v by rw[eq];unfold V;omega]
   exact g
  have cap (i:I):3*b i+V+0*0≤ M i:=by
   change _≤3*a i+2*v+2*0
   rw[eq];unfold V;omega
  have data:Inputs h B 4 e P Q b (demand b (fun _=>0) V 0) M:=by
   simpa only [pow_zero,C_1,one_mul] using re.inputs cap
  have hs:Seal h B 4 e P Q b (demand b (fun _=>0) V 0):=by
   intro i
   refine ⟨B,bd,by simp,rfl,fun _=>rfl,fun j _=>?_⟩
   rw[show 2*b j+demand b (fun _=>0) V 0 j=3*b j+V by unfold demand;omega]
   exact re.raw j
  obtain ⟨R,T,H,U,rp,_,_,_,_,_,_,_,vol,bd'⟩:=data.flexPos60 (fun i=>by have:=cap i;omega)
    (fun i=>Nat.zero_le _) re.trial (c:=0) (V:=V) (fun _=>rfl) ⟨fn0,hs⟩ 0 (by norm_num)
  have np:0<n:=by unfold n;exact_mod_cast pos
  have q:=bd' (zFlex60 e/n) ((if e=13 then 7/13 else 5/8)*V)
  rw [show zFlex60 e/n*(Fintype.card I:ℝ)=zFlex60 e from div_mul_cancel₀ _ np.ne'] at q
  have cost:rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)=
      rootMultiplicity 0 (resultant h B 4 e)+c*e:=by
   rw[resultant_C_mul_left,←pow_mul,mul_comm]
   simpa using rootMultiplicity_mul_X_sub_C_pow (a:=(0:L)) (n:=c*e) rn0
  have te:(∑i,(a i:ℝ))=(∑i,(b i:ℝ))+n*c:=by
    simp only[eq,Nat.cast_add,Finset.sum_add_distrib,Finset.sum_const,
     Finset.card_univ,nsmul_eq_mul,n]
  rw [cost,te,mul_add,←mul_assoc (6*_) n,mul_assoc 6 _ n,div_mul_cancel₀ _ np.ne']
  have vp0:0≤(V:ℝ):=Nat.cast_nonneg _
  have ve:(V:ℝ)=3*c+2*(v:ℝ):=by unfold V;push_cast;rfl
  have cost0:=leadCost68_nonneg e B
  rcases ee with rfl|rfl <;> norm_num[recovery60,zFlex60] at vol q ⊢ <;>
   linarith only[q,ve,mul_le_mul_of_nonneg_left vol vp0,mul_nonneg vp0 rp,
     Nat.cast_nonneg (α:=ℝ) c,Nat.cast_nonneg (α:=ℝ) v,cost0]
theorem billed60 [Fintype I] [Infinite L] {z:ℝ} (pos:0< Fintype.card I)
  (top:e=14→B.coeff 14≠0) (ze:z=zFlex60 e) (lo:13≤ e) (hi:e≤15) (hd:(C (X^c)*h).natDegree=4) (bd:B.natDegree≤ e)
  (rn:resultant (C (X^c)*h) B 4 e ≠0) (hn:h.map (evalRingHom 0)≠0)
  (vp:0< v→ B.map (evalRingHom 0)≠0) (qn:∀i,Q i≠0)
  (pq:∀i,(P i).eval 0≠0∨(Q i).eval 0≠0)
  (fn:∀i,form (C (X^c)*h) 4 (P i) (Q i)≠0)
  (raw:∀i,X^(3*rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))+2*v) ∣
   X^(2*t)*form B e (P i) (Q i)):
  let n:ℝ:=Fintype.card I
  let a:=fun i=>rootMultiplicity 0 (form (C (X^c)*h) 4 (P i) (Q i))
  let M:=capV a (fun _=>0) v
  6*(z/n)*(∑i,(a i:ℝ))+recovery60 e*v-
   rootMultiplicity 0 (resultant (C (X^c)*h) B 4 e)-3*(z/n)^2*(∑i,∑j,kernel P Q M i j)
    +(if e=13 then (if t=0 then 29/2 else 8) else if e=14∧t=0 then 12 else 0)*(v:ℝ)≤(if e=13 then 19 else if e=14 then 14 else 27)*(c:ℝ)+19*t+leadCost68 e B:=by
  have pay (he:e=14) (r:ℕ) (div:C (X^r)∣B):(r:ℝ)≤(100000/441009)*leadCost68 e B:=by
   have mul:r≤(B.coeff 14).rootMultiplicity 0:=by
    apply (le_rootMultiplicity_iff (a:=0) (top he)).mpr
    obtain ⟨qz,hz⟩:=div
    rw[hz,coeff_C_mul,C_0,sub_zero]
    exact dvd_mul_right _ _
   rw[leadCost68,if_pos he,mul_div_cancel₀ _ (by norm_num)]
   exact_mod_cast mul
  have ab:=(billed68 pos (leadCost68_nonneg e B) (.inl ⟨.inr (.inl ⟨ze,rfl,pay⟩),rfl⟩) lo hi hd bd rn hn vp qn pq fn raw)
  by_cases m:e=13
  ·by_cases tt:t=0
   ·rcases Nat.eq_zero_or_pos v with ev|ev
    ·norm_num [m,ev,tt] at ab ⊢;exact ab
    simpa only [if_pos tt] using improved71 pos (.inl m) tt ev ze lo hi hd bd rn hn vp qn pq fn raw
   norm_num [m,tt] at ab ⊢;linarith only [ab,Nat.cast_nonneg (α:=ℝ) t]
  by_cases eq:e=14
  ·by_cases tt:t=0
   ·rcases Nat.eq_zero_or_pos v with ev|ev
    ·norm_num [eq,ev,tt] at ab ⊢;exact ab
    simpa only [if_pos tt] using improved71 pos (.inr eq) tt ev ze lo hi hd bd rn hn vp qn pq fn raw
   norm_num [eq,tt] at ab ⊢;exact ab
  simp only[m,eq,if_false,false_and] at ab ⊢;exact ab
end
end Outside
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6401ContactKerD B6407Prefix Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
namespace Frame
variable {w G H J e:ℕ} {g h B:L[X][X]} {P Q:I→ L[X]} (f:Frame w G H J e g h B P Q)
include f
theorem unmarkedIdle73 [Fintype I] [Infinite L] {z:ℝ}
  (pos:0< Fintype.card I) (ze:z=zFlex60 e)
  (top:e=14→B.coeff 14≠0) (lo:13≤ e) (hi:e≤15) (x:Option L) (T:L[X])
  (raw:∀i,X^(3*valueG w H 4 h P Q x i+2*varG w G g x) ∣
   X^(2*tord T x)*form (chart w J B x) e (up w P Q x i) (dn Q x i))
  (p:Option L→ I→ℕ) (pe:p x=fun _=>0)
  (y:L) (ee:e=14) (tt:tord T x=0) (pv:0<varG w G g x):
  ∃c:ℕ,(C (X^c):L[X][X])∣chart w H h x ∧
  let n:ℝ:=Fintype.card I
  6*(z/n)*(∑i,(valueG w H 4 h P Q x i:ℝ))+recovery60 e*varG w G g x-
   varRes w H J e h B x-3*(z/n)^2*(∑i,∑j,metric w G H g h P Q p x i j)
    +20/n*(∑i,((if ((up w P Q x i).eval 0=y*(dn Q x i).eval 0) then 1 else 0:ℕ):ℝ))≤(if e=13 then 20 else if e=14 then 21 else 27)*(c:ℝ)+19*tord T x+leadCost68 e (chart w J B x):=by
  have n:=chart_ne f.hSheet.gn w H x
  obtain ⟨c,u,v,pr⟩:=primitiveFactor n.1
  have bd:(chart w J B x).natDegree≤ e:=by
   by_cases bn:B=0
   ·subst B
    cases x
    ·exact (infinity_ordinate _ _ _).trans f.sheet.bd
    exact natDegree_map_le.trans f.sheet.bd
   exact (chart_ne bn w J x).2.trans_le f.sheet.bd
  have hd:=n.2.trans f.hd
  have rn:=f.chart_rn x
  have fn (i:I):form (chart w H h x) 4 (up w P Q x i) (dn Q x i)≠0:=by
   rw[up,dn,form_place 4 f.hc (f.sheet.pd i)]
   exact uni_ne (f.fn i) _ _
  refine ⟨c,⟨u,v⟩,?_⟩
  rw[v] at hd
  rw[v] at rn
  unfold valueG at raw
  rw[v] at fn raw
  unfold metric valueG varRes
  rw[pe,v]
  have localTop:e=14→(chart w J B x).coeff 14≠0:=by
   intro eq
   rw[coeChart]
   exact uni_ne (top eq) _ _
  have pay:=Outside.paidIdle73 (P:=up w P Q x) (Q:=dn Q x) (c:=c) (h:=u) (B:=chart w J B x) (v:=varG w G g x) (t:=tord T x) pos ee y tt pv ze lo hi hd bd rn pr (f.posPrim x)
   (fun i=>uni_ne (f.sheet.qn i) _ _) (f.sheet.local_pair x) fn raw
  exact pay
theorem unmarked60 [Fintype I] [Infinite L] {z:ℝ}
  (pos:0< Fintype.card I) (ze:z=zFlex60 e)
  (top:e=14→B.coeff 14≠0) (lo:13≤ e) (hi:e≤15) (x:Option L) (T:L[X])
  (raw:∀i,X^(3*valueG w H 4 h P Q x i+2*varG w G g x) ∣
   X^(2*tord T x)*form (chart w J B x) e (up w P Q x i) (dn Q x i))
  (p:Option L→ I→ℕ) (pe:p x=fun _=>0):
  ∃c:ℕ,(C (X^c):L[X][X])∣chart w H h x ∧
  let n:ℝ:=Fintype.card I
  6*(z/n)*(∑i,(valueG w H 4 h P Q x i:ℝ))+recovery60 e*varG w G g x-
   varRes w H J e h B x-3*(z/n)^2*(∑i,∑j,metric w G H g h P Q p x i j)
    +(if e=13 then (if tord T x=0 then 29/2 else 8) else if e=14∧tord T x=0 then 12 else 0)*(varG w G g x:ℝ)≤(if e=13 then 19 else if e=14 then 14 else 27)*(c:ℝ)+19*tord T x+leadCost68 e (chart w J B x):=by
  have n:=chart_ne f.hSheet.gn w H x
  obtain ⟨c,u,v,pr⟩:=primitiveFactor n.1
  have bd:(chart w J B x).natDegree≤ e:=by
   by_cases bn:B=0
   ·subst B
    cases x
    ·exact (infinity_ordinate _ _ _).trans f.sheet.bd
    exact natDegree_map_le.trans f.sheet.bd
   exact (chart_ne bn w J x).2.trans_le f.sheet.bd
  have hd:=n.2.trans f.hd
  have rn:=f.chart_rn x
  have fn (i:I):form (chart w H h x) 4 (up w P Q x i) (dn Q x i)≠0:=by
   rw[up,dn,form_place 4 f.hc (f.sheet.pd i)]
   exact uni_ne (f.fn i) _ _
  refine ⟨c,⟨u,v⟩,?_⟩
  rw[v] at hd
  rw[v] at rn
  unfold valueG at raw
  rw[v] at fn raw
  unfold metric valueG varRes
  rw[pe,v]
  have localTop:e=14→(chart w J B x).coeff 14≠0:=by
   intro eq
   rw[coeChart]
   exact uni_ne (top eq) _ _
  have pay:=Outside.billed60 (P:=up w P Q x) (Q:=dn Q x) (c:=c) (h:=u) (B:=chart w J B x) (v:=varG w G g x) (t:=tord T x) pos localTop ze lo hi hd bd rn pr (f.posPrim x)
   (fun i=>uni_ne (f.sheet.qn i) _ _) (f.sheet.local_pair x) fn raw
  exact pay
end Frame
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
end
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Field44
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
def net68 (x:Option L):ℝ:=
 t.excess60 x-leadCost68 t.tier.e (chart W₀ t.tier.J A x)
theorem leNet68 (x:Option L):t.net68 x≤t.excess60 x:=
 sub_le_self _ (leadCost68_nonneg _ _)
theorem net13 (he:t.tier.e=13) (x:Option L):t.net68 x=t.excess60 x:=by
 simp [net68,leadCost68,show t.tier.e≠14 by omega]
theorem top68 (he:t.tier.e=14):A.coeff 14≠0:=by
 have d:=t.tier.actual14 he
 have n:A≠0:=by intro z;rw[z,natDegree_zero] at d;omega
 simpa only [d] using (show A.coeff A.natDegree≠0 from leadingCoeff_ne_zero.mpr n)
theorem restore68 (b₀:ℝ) (bound:(∑x∈places t.W,t.net68 x)≤b₀):
 (∑x∈places t.W,t.excess60 x)≤b₀+(if t.tier.e=14 then ((t.tier.J:ℝ)-14*(W₀:ℕ))/(100000/441009) else 0):=by
 simp only [net68,Finset.sum_sub_distrib] at bound
 refine (sub_le_iff_le_add.mp bound).trans (add_le_add_right ?_ _)
 by_cases eq:t.tier.e=14
 ·have nz:=t.top68 eq
  have c:=t.tier.bc 14 nz
  have u:(A.coeff 14).natDegree≤t.tier.J-14*W₀:=by omega
  have m:=boundUni t.W nz u
  simp only [leadCost68,if_pos eq,coeChart,←Finset.sum_div,←Nat.cast_sum]
  rw[←show ((t.tier.J-14*W₀:ℕ):ℝ)=(t.tier.J:ℝ)-14*(W₀:ℕ) by
      rw[Nat.cast_sub (show 14*W₀≤t.tier.J by omega)];push_cast;rfl]
  exact div_le_div_of_nonneg_right (by exact_mod_cast m) (by norm_num)
 simp only [leadCost68,if_neg eq,Finset.sum_const_zero,le_refl]
include NL in
theorem unsite70 (x:Option L) (hx:¬token D x=1)
  (zero:∀y,x=some y→ marksLow D T y=0):
  ∃c:ℕ,(C (X^c):BiPoly L)∣chart W₀ H₀ h₀ x∧t.net68 x+(if t.tier.e=13 then (if tord (μ T) x=0 then 29/2 else 8) else if t.tier.e=14∧tord (μ T) x=0 then 12 else 0)*(varG W₀ t.tier.G a x:ℝ)≤(if t.tier.e=13 then 19 else if t.tier.e=14 then 14 else 27)*(c:ℝ)+19*tord (μ T) x:=by
  have tx:token D x=0:=by have:=token_le D x;omega
  let p:=wage t.P t.Q (target D) (marksLow D T)
  have px:p x=fun _=>0:=by
   funext i
   cases x with
   | none=>rfl
   | some y=>simp only[p,wage,zero y rfl,ite_self]
  have n:0< Fintype.card (↥t.labels):=by
   rw[Fintype.card_coe]
   exact lt_of_lt_of_le (by decide:0<70000000) t.n
  obtain ⟨c,div,fee⟩:=t.frame.unmarked60 n rfl t.top68 t.tier.low t.tier.high x (μ T) (t.raw NL x) p px
  refine ⟨c,div,?_⟩
  unfold net68
  rw [sub_add_eq_add_sub]
  apply sub_le_iff_le_add.mpr
  unfold excess60
  simp only[←show p=wage t.P t.Q (target D) (marksLow D T) from rfl,metricW,capW,tx,
   Nat.add_zero,px,Nat.cast_zero,Finset.sum_const_zero,mul_zero,add_zero,sub_zero]
  simp only[metric,px] at fee
  exact fee
include NL in
theorem unsite60 (x:Option L) (hx:¬token D x=1)
  (zero:∀y,x=some y→ marksLow D T y=0):
  ∃c:ℕ,(C (X^c):BiPoly L)∣chart W₀ H₀ h₀ x∧t.net68 x≤(if t.tier.e=13 then 20 else if t.tier.e=14 then 14 else 27)*(c:ℝ)+19*tord (μ T) x:=by
  obtain ⟨c,dv,b⟩:=t.unsite70 NL x hx zero
  refine ⟨c,dv,le_trans (le_add_of_nonneg_right (by split_ifs<;>positivity)) (b.trans ?_)⟩
  exact add_le_add (mul_le_mul_of_nonneg_right (by split_ifs <;> norm_num) (Nat.cast_nonneg c)) le_rfl
end Survey
end Field44
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitFlexOutside60

section UnitFlexFinite60
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Field44
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
variable {s:KerD45Syzygy D} {r U:K[X]}
local notation "ordK("x","P")" => rootMultiplicity x (μ P)
open Twin (unit60)
set_option maxHeartbeats 2000000
include NL in
theorem finiteOne60
  {f:Twin s} (m:Clip f T r U) (tp:TInput47 D T) (rn:r≠0)
  (aux:∃V:K[X],D.gj 2=U*V∧IsCoprime r V)
  (x:L) (hx:¬token D (some x)=1)
  (c:ℝ) (hc:c=0∨c=1∧(μ (D.gj 2)).eval x=0∧t.tier.e=13∧μ (D.gj 2)∣A.coeff 13∧∃j:I,point j=x∧D.k j=1∧T.eval (BinaryIRSProfile.domain j)≠0):
  t.net68 (some x)+c≤(if x∈lowSet D then lowBase60 t.tier.e else 0)+
   (40*(ordK(x,U):ℝ)+50*ordK(x,T)+23*ordK(x,r)+unit60 t.tier.e*ordK(x,m.q)):=by
  by_cases hx':∃j:I,point j=x∧D.k j=1∧T.eval (BinaryIRSProfile.domain j)≠0
  ·obtain ⟨j,rfl,hj,cl⟩:=hx'
   have hj':point j∈lowSet D:=Finset.mem_image.mpr
    ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,rfl⟩
   rw[if_pos hj']
   obtain ⟨d,div,fee⟩:=t.lowSingle60 NL j hj cl c (hc.imp_right fun h=>⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩)
   have b:=m.finite t.ct tp aux (point j) hx div
   refine (add_le_add_left (t.leNet68 _) _).trans (fee.trans ?_)
   have b':3*(d:ℝ)≤3*ordK(point j,U)+3*ordK(point j,T)+ordK(point j,m.q):=by exact_mod_cast b
   have h1:0≤(ordK(point j,r):ℝ):=by positivity
   have h2:0≤(ordK(point j,T):ℝ):=by positivity
   have h3:0≤(ordK(point j,U):ℝ):=by positivity
   have h4:0≤(ordK(point j,m.q):ℝ):=by positivity
   unfold unit60
   split_ifs<;>linarith only[b',h1,h2,h3,h4]
  have cz:c=0:=hc.resolve_right (fun k=>hx' k.2.2.2.2)
  rw[cz,add_zero]
  have zero:∀y,some x=some y→marksLow D T y=0:=by
   intro y eq
   obtain rfl:=Option.some.inj eq
   by_cases ongrid:∃j:I,point j=x
   case neg=>exact off_marksLow D T ongrid
   obtain ⟨j,rfl⟩:=ongrid
   rw[marksLow_eq,badgeLow,if_neg]
   rintro (k|ll)
   ·apply hx
    rw[token,marks_eq,badge,if_pos k]
   exact hx' ⟨j,rfl,ll⟩
  obtain ⟨d,div,pay⟩:=t.unsite60 NL (some x) hx zero
  have b:=m.finite t.ct tp aux x hx div
  have dc:0≤(if x∈lowSet D then lowBase60 t.tier.e else 0):=by
   unfold lowBase60;split_ifs<;>norm_num
  refine pay.trans (le_trans ?_ (le_add_of_nonneg_left dc))
  change (if t.tier.e=13 then 20 else if t.tier.e=14 then 14 else 27)*(d:ℝ)+19*ordK(x,T)≤_
  have b':3*(d:ℝ)≤3*ordK(x,U)+3*ordK(x,T)+ordK(x,m.q):=by exact_mod_cast b
  unfold unit60
  split_ifs<;>linarith only[b',Nat.cast_nonneg (α:=ℝ) d,Nat.cast_nonneg (α:=ℝ) (ordK(x,U)),
    Nat.cast_nonneg (α:=ℝ) (ordK(x,r)),Nat.cast_nonneg (α:=ℝ) (ordK(x,T))]
theorem unmarkedSplit60 :
  (∑x∈(places t.W).filter (fun x=>¬token D x=1),t.excess60 x)=
  t.excess60 none + ∑x∈t.W.filter (fun x=>¬token D (some x)=1),t.excess60 (some x):=by
  rw[Finset.sum_filter,places,Finset.sum_insert (by simp),Finset.sum_image
   (show Function.Injective (some:L→ Option L) from fun _ _ h=>Option.some.inj h).injOn,
   Finset.sum_filter,if_pos (show ¬token D none=1 by rw[token];omega)]

theorem unmarkedSplit68 :
  (∑x∈(places t.W).filter (fun x=>¬token D x=1),t.net68 x)=
  t.net68 none + ∑x∈t.W.filter (fun x=>¬token D (some x)=1),t.net68 (some x):=by
  rw[Finset.sum_filter,places,Finset.sum_insert (by simp),Finset.sum_image
   (show Function.Injective (some:L→ Option L) from fun _ _ h=>Option.some.inj h).injOn,
   Finset.sum_filter,if_pos (show ¬token D none=1 by rw[token];omega)]
end Survey
end Field44
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitFlexFinite60

section UnitFlexSignal60
section EarlierProof
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
theorem scale60 (z η n w H G q p N A r budget:ℝ)
  (zl:13/2≤ z) (zu:z≤46/5) (hl:19/10≤ η) (nn:70000000≤ n) (wl:0≤ w) (hlH:0≤ H)
  (hu:H≤4572420) (gl:0≤ G) (nl:0≤ N) (nu:N≤2097152)
  (al:0≤ A) (au:A≤1477060) (ru:r≤9030)
  (ql:0≤ q) (qu:q≤ n*r) (pn:n*A≤ p)
  (ineq:6*(z/n)*(n*H+4*q)+6*(z/n)*η*p-
  3*(z/n)^2*(3*(n*H+4*q)+2*n*G+2*p+n*N+(n-1)*(n*w+2*q))≤ budget):
  6*z*(H+4*r+η*A)-3*z^2*(w+2*r)≤ budget+70+G/100000:=by
 have n0:0< n:=by linarith
 have z0:0≤ z:=by linarith
 have s0:0≤ z/n:=by positivity
 have sl:z/n≤1/1000:=(div_le_iff₀ n0).mpr (by linarith)
 have pay:=mul_nonneg (mul_nonneg s0
   (show 0≤ η-z/n by linarith)) (sub_nonneg.mpr pn)
 have ext:=mul_nonneg (sq_nonneg (z/n)) (show 0≤ n*w+2*q by positivity)
 have pq:=mul_nonneg (sq_nonneg (z/n)) (sub_nonneg.mpr qu)
 have rr:0≤ r:=nonneg_of_mul_nonneg_right (ql.trans qu) n0
 have qr:=(div_le_iff₀ n0).mpr (show q≤ r*n by rwa [mul_comm])
 have aux:6*(z/n)*(n*H+4*q)+6*(z/n)*η*(n*A)-
    3*(z/n)^2*(3*(n*H+4*(n*r))+2*n*G+2*(n*A)+n*N+n*(n*w+2*q))≤ budget:=by
  linarith only[ineq,pay,ext,pq]
 have pc:6*z*(H+4*(q/n)+η*A)-3*z^2*(w+2*(q/n))≤
   budget+3*z^2/n*(3*(H+4*r)+2*G+2*A+N):=by
  field_simp at aux ⊢
  linarith only[aux]
 have dc:3*z^2/n≤254/70000000:=(div_le_iff₀ n0).mpr (by
   linarith only[nn,mul_self_le_mul_self z0 zu])
 have dm:=mul_le_mul_of_nonneg_right dc (show 0≤3*(H+4*r)+2*G+2*A+N by positivity)
 have qz:=mul_nonneg (mul_nonneg z0 (show 0≤ z-4 by linarith)) (sub_nonneg.mpr qr)
 linarith only[pc,qz,dm,nu,au,hu,ru,gl]
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Field44
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open B6430Wall1R AbForce48 LinearJet.Pencil.Reduced.Roof47
variable {s:KerD45Syzygy D} {r U:K[X]}
local notation "ordK("x","P")" => rootMultiplicity x (μ P)
open Twin (unit60)
include t in
theorem excessSum60:
  let z:ℝ:=zFlex60 t.tier.e
  let n:ℝ:=Fintype.card (↥t.labels)
  let p:=wage t.P t.Q (target D) (marksLow D T)
  let η:ℝ:=etaFlex60 t.tier.e
  let N₀:=2097152-(D.n0:ℝ)-D.n1
  6*(z/n)*massV H₀ 4 t.Q+6*(z/n)*η*massK t.W p+29*N₀-3*(η+3)^2*N₀+
  recovery60 t.tier.e*(t.tier.G:ℝ)-
  ((t.tier.e:ℝ)*(H₀:ℕ)+4*t.tier.J-4*t.tier.e*(W₀:ℕ))-
  3*(z/n)^2*(3*massV H₀ 4 t.Q+2*n*t.tier.G+2*massK t.W p+n*N₀+areaD W₀ t.Q) ≤
   ∑x∈places t.W,t.excess60 x:=by
  intro z n p η N₀
  simp only[excess60,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
   t.totalA,t.totalG,t.totalToken]
  apply sub_le_sub
  ·exact sub_le_sub le_rfl t.totalRes
  ·exact mul_le_mul_of_nonneg_left t.totalMetricW (by positivity)
theorem line60 (ax budget:ℝ) (ax0:0≤ax) (ax1:ax≤1477060)
 (cnt:(Fintype.card (↥t.labels):ℝ)*ax≤massK t.W (wage t.P t.Q (target D) (marksLow D T)))
 (width:b+T.natDegree≤9030) (hht:H₀≤4572420)
 (bound:(∑x∈places t.W,t.excess60 x)≤budget):
 let w:ℝ:=W₀
 let ht:ℝ:=H₀
 let z:ℝ:=zFlex60 t.tier.e
 let η:ℝ:=etaFlex60 t.tier.e
 let r:ℝ:=(b:ℝ)+T.natDegree
 6*z*(ht+4*r+η*ax)-3*z^2*(w+2*r)≤
  budget-(29-3*(η+3)^2)*(2097152-(D.n0:ℝ)-D.n1)-
  recovery60 t.tier.e*t.tier.G+
  ((t.tier.e:ℝ)*ht+4*t.tier.J-4*t.tier.e*w)+70+(t.tier.G:ℝ)/100000:=by
 intro w ht z η r
 have p:=(t.excessSum60).trans bound
 have ne:70000000≤(Fintype.card (↥t.labels):ℝ):=by rw[Fintype.card_coe];exact_mod_cast t.n
 have low:0≤2097152-(D.n0:ℝ)-D.n1:=by
  have k:=D.n_sum_eq_N
  norm_num[N] at k
  have nn:(D.n0:ℝ)+D.n1≤2097152:=by exact_mod_cast (by omega:D.n0+D.n1≤2097152)
  linarith
 have up:2097152-(D.n0:ℝ)-D.n1≤2097152:=by linarith
 apply scale60 z η (Fintype.card (↥t.labels)) w ht t.tier.G _
   (massK t.W (wage t.P t.Q (target D) (marksLow D T))) _ ax r _
   (by unfold z zFlex60;split_ifs<;>norm_num) (by unfold z zFlex60;split_ifs<;>norm_num)
   (by unfold η etaFlex60;split_ifs<;>norm_num)
   ne (by unfold w;positivity) (by unfold ht;positivity) (by unfold ht;exact_mod_cast hht)
   (by positivity) low up ax0 ax1 (by unfold r;exact_mod_cast width) _ t.totalQ cnt
 ·norm_num only [massV,areaD,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at p
  unfold w ht z η
  norm_num only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only[p]
 exact Finset.sum_nonneg fun _ _=>Nat.cast_nonneg _
end Survey
end Field44
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Field44
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
def need60 (D:KerD45Data) (T:K[X]) (ℓ:ℕ):ℝ:=1477060-(ℓ:ℝ)-Tloss47 D T
theorem signalOne60 {ℓ:ℕ} {c p q:K[X]} {A B:K[X]}
  (pa:p=c*A) (qb:q*T=c*B) (unit:IsCoprime q Ndom)
  (many:1477060≤(fitsProjective47 D p (q*T) T \ (Finset.univ.filter fun i=>D.k i=0)).card+ℓ+Tloss47 D T):
  need60 D T ℓ≤∑j:I,((if (μ A).eval (point j)=ι (D.y j)*(μ B).eval (point j)
      then badgeLow D T j else 0:ℕ):ℝ):=by
  let J:=fitsProjective47 D p (q*T) T \ (Finset.univ.filter fun i=>D.k i=0)
  have u:(1477060:ℝ)≤(J.card:ℝ)+ℓ+Tloss47 D T:=by exact_mod_cast many
  refine le_trans (b:=(J.card:ℝ)) (by unfold need60;linarith only[u]) ?_
  rw[show (J.card:ℝ)=∑i:I,if i∈J then (1:ℝ) else 0 by
    rw[←Finset.sum_filter,show Finset.univ.filter (fun i=>i∈J)=J by ext i; exact
      ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩,
      Finset.sum_const,nsmul_eq_mul,mul_one]]
  refine Finset.sum_le_sum fun i _=>?_
  by_cases hi:i∈J
  ·obtain ⟨hf,hk⟩:=Finset.mem_sdiff.mp hi
   obtain ⟨m,tn,a⟩:=Finset.mem_filter.mp hf
   have n:(q*T).eval (BinaryIRSProfile.domain i)≠0:=by
     rw[eval_mul];exact mul_ne_zero (grid_unit47 unit i) tn
   rw[qb,eval_mul] at n
   rw[pa,qb,eval_mul,eval_mul,←mul_assoc,mul_comm (D.y i),mul_assoc] at a
   have eq:(μ A).eval (point i)=ι (D.y i)*(μ B).eval (point i):=by
      change (A.map ι).eval _=_*(B.map ι).eval _
      rw[point,eval_map_apply,eval_map_apply,←map_mul]
      exact congrArg ι (mul_left_cancel₀ (left_ne_zero_of_mul n) a)
   have k:D.k i≠0:=fun h=>hk (Finset.mem_filter.mpr ⟨m,h⟩)
   have gg:2≤D.k i∨D.k i=1∧T.eval (BinaryIRSProfile.domain i)≠0:=by
    by_cases h:2≤D.k i
    ·exact .inl h
    exact .inr ⟨by omega,tn⟩
   rw[ite_eq_left hi,ite_eq_left eq,badgeLow,ite_eq_left gg];norm_num
  ·rw[ite_eq_right hi];exact Nat.cast_nonneg _
structure Joined60 (D:KerD45Data) (T r U:K[X]) (ℓ:ℕ) (P Q:ι'→ L[X]):Prop where
  signal:∀i,need60 D T ℓ≤∑j:I,(wage P Q (target D) (marksLow D T) (some (point j)) i:ℝ)
  cop:∀i,IsCoprime (μ r) (Q i)
  det:∀i j,μ r∣P i*Q j-Q i*P j
  val:∀i,∃C₀ M:L[X],IsCoprime (μ r) C₀∧IsCoprime (μ r) M ∧
   C₀^4*Push.form (D.f1.map μ) 4 (P i) (Q i)=(μ r)^4*(μ U)*M
  rc:IsCoprime r Ndom
  detT:∀i j,μ T∣P i*Q j-Q i*P j
  uv68:U∣r
  valT:∃G:L[X],G∣μ T∧G∣μ (EuclideanDomain.gcd T (D.gj 0))∧∀i,∃C₀ M:L[X],IsCoprime (μ T) C₀∧IsCoprime (μ T) M ∧
   C₀^4*Push.form (D.f1.map μ) 4 (P i) (Q i)=(μ T)^4*G*M
  den71:∀i,μ T∣Q i
namespace Survey
variable {ix b ℓ:ℕ} {r U:K[X]} {a A:BiPoly L} (t:Survey D T ix b dL a A)
theorem signal60 (j:Joined60 D T r U ℓ t.P t.Q):
  (Fintype.card (↥t.labels):ℝ)*need60 D T ℓ≤ massK t.W (wage t.P t.Q (target D) (marksLow D T)):=by
  rw[massK,Finset.sum_comm]
  have b (i:↥t.labels):need60 D T ℓ≤∑x∈places t.W,(wage t.P t.Q (target D) (marksLow D T) x i:ℝ):=by
   rw[on_grid t.inc _ (by rw[wage,Nat.cast_zero]) (fun x n=>by simp[wage,off_marksLow D T n])]
   exact j.signal i
  have m:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>b i
  rw[Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at m
  exact m
end Survey
end Field44
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitFlexSignal60
