import ProximityPrize.SubmissionLower.LegacyPart184
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.GroupTheory.GroupAction.Basic
import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.LegacyPart115
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option linter.all false
set_option Elab.async false
section GroupLegacyPart185
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit false
set_option maxHeartbeats 220000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable{F:Type*} [Field F]
local notation "η" => algebraMap (Polynomial F) (FractionRing (Polynomial F))
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
local notation "π₁" => (mapRingHom η)
open Koala73.Square
variable{r H e g:ℕ}{P:Polynomial (Polynomial (Polynomial F))}{R S:Polynomial (Polynomial F)}
local notation "atX" => fun z : F => (mapRingHom (evalRingHom z))
theorem single_mix(hx:∀i,(P.coeff i).natDegree≤r)
  (hz:∀i,narrow (P.coeff i) H)(c:F):
  (P.eval (C (C c))).natDegree≤r∧narrow (P.eval (C (C c))) H:=by
 rw[eval_eq_sum]
 constructor
 · apply natDegree_sum_le_of_forall_le
   intro i _
   dsimp only
   rw[←map_pow]
   exact(natDegree_mul_C_le ..).trans (hx i)
 intro j
 rw[coeff_sum]
 apply natDegree_sum_le_of_forall_le
 intro i _
 dsimp only
 rw[←map_pow,←map_pow,coeff_mul_C]
 exact(natDegree_mul_C_le ..).trans (hz i j)
theorem short_free{A L:Type*} [CommRing A][IsDomain A][Field L]{R S:A[X]}
  (f:A →+* L)(hi:Function.Injective f)(hc:IsCoprime (R.map f) (S.map f))(hr:R≠0)
  (U V:A[X])(_hu:U.natDegree<R.natDegree)(hv:V.natDegree<R.natDegree)
  (he:U*R+V*S=0):U=0∧V=0:=by
 have hh:R∣V*S:=by
  rw[eq_neg_of_add_eq_zero_right he]
  exact dvd_neg.mpr (dvd_mul_left R U)
 have hd:R.map f∣V.map f:=by
  apply hc.dvd_of_dvd_mul_right
  rw[←Polynomial.map_mul]
  obtain⟨z,hZ⟩:=hh
  rw[hZ,Polynomial.map_mul]
  exact dvd_mul_right _ _
 have hz:V=0:=by
  by_contra hn
  have hn':V.map f≠0:=fun h=>hn
   (Polynomial.map_injective _ hi (h.trans (Polynomial.map_zero _).symm))
  have ht:=natDegree_le_of_dvd hd hn'
  rw[natDegree_map_eq_of_injective hi,natDegree_map_eq_of_injective hi] at ht
  exact not_le_of_gt hv ht
 rw[hz,zero_mul,add_zero] at he
 exact⟨(mul_eq_zero.mp he).resolve_right hr,hz⟩
theorem peel{t p:F[X]}(ht:g≤t.natDegree)(hp:p.natDegree≤r)
  (hd:t∣p):∃q:F[X],q.natDegree≤r-g∧p=q*t:=by
 by_cases h:p=0
 · exact⟨0,by simp,by rw[h,zero_mul]⟩
 obtain⟨q,rfl⟩:=hd
 refine⟨q,?_,mul_comm _ _⟩
 rw[natDegree_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)] at hp
 omega
theorem price_pair{s:Finset F}(hr:R≠0)(hc:IsCoprime (R.map η) (S.map η))
  (hrz:narrow R H)(hsz:narrow S H)(hs:S.natDegree≤R.natDegree)
  (t:F→F[X])(h:∀z∈s,g≤(t z).natDegree∧(t z).natDegree≤R.natDegree ∧
   t z∣R.map (evalRingHom z)∧t z∣S.map (evalRingHom z)):
  s.card*g≤2*R.natDegree*H:=by
 by_cases hn:s.Nonempty
 · by_cases hg:g=0
   · simp[hg]
   obtain⟨z,hz⟩:=hn
   have hgr:=(h z hz).1.trans (h z hz).2.1
   have hp:=fun z hz=>peel (h z hz).1 (natDegree_map_le (p:=R)) (h z hz).2.2.1
   have hq:=fun z hz=>peel (h z hz).1 (natDegree_map_le.trans hs) (h z hz).2.2.2
   choose! p hp₁ hp₂ using hp
   choose! q hq₁ hq₂ using hq
   have hm:=Koala73.Square.price (s:=s) hrz hsz (short_free η (IsFractionRing.injective _ _) hc hr) (by omega) p q t hp₁ hq₁ hp₂ hq₂
   rwa[Nat.sub_sub_self hgr] at hm
 simp[not_nonempty_iff_eq_empty.mp hn]
end Koala73.Polar
end
end
end GroupLegacyPart185
section GroupLegacyPart186
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable{F:Type*} [Field F]
local notation "η" => algebraMap (Polynomial F) (FractionRing (Polynomial F))
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
local notation "π₁" => (mapRingHom η)
open Koala73.Square
variable{r H e g:ℕ}{P:Polynomial (Polynomial (Polynomial F))}{R S:Polynomial (Polynomial F)}
theorem total[Fintype F]{s:Finset F}
  (hp:P.IsPrimitive)
  (hx:∀i,(P.coeff i).natDegree≤e)
  (hz:∀i,narrow (P.coeff i) H)
  (hc:e*P.natDegree<Fintype.card F)
  (hv:∀z∈s,specialize P z≠0∧g≤(specialize P z).content.natDegree):
  s.card*g≤2*e*H:=by
 obtain⟨j,hj,hm⟩:=pick_max hp.ne_zero
 obtain⟨c,hf⟩:=pick_good hp hj ((Nat.mul_le_mul_right _ (hx j)).trans_lt hc)
 obtain⟨hn,hw⟩:=single_mix hm hz c
 refine le_trans (price_pair hj hf (hz j) hw hn (fun z=>(specialize P z).content) ?_)
  (Nat.mul_le_mul_right H (Nat.mul_le_mul_left 2 (hx j)))
 intro z hzs
 refine⟨(hv z hzs).2,?_,?_,picked_dvd P z c⟩
 · obtain⟨i,hi⟩:=support_nonempty.mpr (hv z hzs).1
   have ht:=natDegree_le_of_dvd (content_dvd_coeff (p:=specialize P z) i) (Polynomial.mem_support_iff.mp hi)
   rw[specialize,coeff_map] at ht
   exact ht.trans ((natDegree_map_le (f:=evalRingHom z) (p:=P.coeff i)).trans (hm i))
 · have ht:=content_dvd_coeff (p:=specialize P z) j
   rw[specialize,coeff_map] at ht
   exact ht
end Koala73.Polar
end
end
end GroupLegacyPart186
section GroupLegacyPart187
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable{F:Type*} [Field F]
local notation "η" => algebraMap (Polynomial F) (FractionRing (Polynomial F))
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
local notation "π₁" => (mapRingHom η)
open Koala73.Square
variable{r H e g:ℕ}{P:Polynomial (Polynomial (Polynomial F))}{R S:Polynomial (Polynomial F)}
theorem split_at(P:Aj)(z:F):
  specialize P z=C (P.content.map (evalRingHom z))*specialize P.primPart z:=by
 have h:=congrArg (fun q:Aj=>specialize q z) (eq_C_content_mul_primPart P)
 dsimp only[specialize] at h
 rw[Polynomial.map_mul,map_C] at h
 exact h
theorem split_dvd(G R:Bi)(z:F)
  (hn:G.map (evalRingHom z)≠0)
  (hd:G.map η∣R.map η):
  G.map (evalRingHom z)∣R.map (evalRingHom z):=by
 have hq:G.primPart∣R:=by
  apply(isPrimitive_primPart _).dvd_of_fraction_map_dvd_fraction_map (K:=FractionRing F[X])
  refine dvd_trans ?_ hd
  obtain⟨x,hx⟩:=primPart_dvd G
  have hv:=congrArg (Polynomial.map η) hx
  rw[Polynomial.map_mul] at hv
  exact⟨_,hv⟩
 have ht:=congrArg (Polynomial.map (evalRingHom z)) (eq_C_content_mul_primPart G)
 rw[Polynomial.map_mul,Polynomial.map_C] at ht
 rw[ht] at hn ⊢
 have hu:=isUnit_C.mpr (isUnit_iff_ne_zero.mpr (C_ne_zero.mp (left_ne_zero_of_mul hn)))
 rw[mul_comm]
 apply(associated_mul_unit_left (G.primPart.map (evalRingHom z)) _ hu).dvd_iff_dvd_left.mpr
 obtain⟨x,rfl⟩:=hq
 rw[Polynomial.map_mul]
 exact dvd_mul_right _ _
theorem split_bounds(hp:P≠0)
  (hx:∀i,(P.coeff i).natDegree≤e)
  (hz:∀i,narrow (P.coeff i) H):
  P.content.natDegree≤e∧(∀i,(P.primPart.coeff i).natDegree≤e)
   ∧ ∀i,narrow (P.primPart.coeff i) H:=by
 obtain⟨j,hj⟩:=support_nonempty.mpr hp
 refine⟨(natDegree_le_of_dvd (content_dvd_coeff j) (Polynomial.mem_support_iff.mp hj)).trans
  (hx j),?_⟩
 have hk (i:ℕ):P.coeff i=P.content*P.primPart.coeff i:=by
  have h:=congrArg (fun q:Aj=>q.coeff i) (eq_C_content_mul_primPart P)
  rw[coeff_C_mul] at h
  exact h
 have hh (i:ℕ):(P.primPart.coeff i).natDegree≤e∧narrow (P.primPart.coeff i) H:=by
  by_cases hi:P.primPart.coeff i=0
  · rw[hi]
    exact⟨by simp,fun j=>by simp⟩
  have hn:P.coeff i≠0:=(hk i).symm ▸ mul_ne_zero (mt content_eq_zero_iff.mp hp) hi
  have hd:P.primPart.coeff i∣P.coeff i:=⟨P.content,(hk i).trans (mul_comm ..)⟩
  exact⟨(natDegree_le_of_dvd hd hn).trans (hx i),(hz i).factor hn hd⟩
 exact⟨fun i=>(hh i).1,fun i=>(hh i).2⟩
end Koala73.Polar
end
end
end GroupLegacyPart187
section GroupLegacyPart188
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable{F:Type*} [Field F]
local notation "η" => algebraMap (Polynomial F) (FractionRing (Polynomial F))
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
local notation "π₁" => (mapRingHom η)
open Koala73.Square
variable{r H e g:ℕ}{P:Polynomial (Polynomial (Polynomial F))}{R S:Polynomial (Polynomial F)}
variable{m p d n E:ℕ}{q b:Polynomial (Polynomial (Polynomial F))}{s S:Finset F}
local notation "L₀" => FractionRing (Polynomial F)
local notation "τ" => algebraMap (Polynomial L₀) (FractionRing (Polynomial L₀))
def fleck(q:Aj):=byCoeff (byCoeff (speed F)) q
def cert(q:Aj)(m:ℕ):=
 q.coeff m*resultant q (derivative q) m m*resultant q (fleck q) m m
theorem cert_narrow(hq:∀i,narrow (q.coeff i) H):
  narrow (cert q m) ((4*m+1)*H):=by
 let v:=(Size.deg F).lift
 have hc:v.lift.ok q H:=hq
 have hb:v.lift.ok (fleck q) H:=by
  intro i j
  rw[fleck,byCoeff_at,byCoeff_at,speed_eq]
  exact(natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (hq i j))
 have hk:=v.mul (v.mul (hc m) (v.res m m hc (v.der_ok hc))) (v.res m m hc hb)
 rw[show(4*m+1)*H=H+(m*H+m*H)+(m*H+m*H) by ring]
 exact hk
theorem cert_ne(he:q.natDegree=m)(hm:0< m)
  (hy:resultant q (derivative q) m m≠0)(hb:resultant q (fleck q) m m≠0):
  cert q m≠0:=by
 refine mul_ne_zero (mul_ne_zero ?_ hy) hb
 rw[←he,coeff_natDegree]
 apply leadingCoeff_ne_zero.mpr
 intro h
 rw[h,natDegree_zero] at he
 omega
theorem spec_deg{z:F}(he:q.natDegree=m)(hpos:0< m)(hc:(cert q m).map (evalRingHom z)≠0):
  (specialize q z).natDegree=m ∧
  ((specialize q z).map η).Separable ∧
  ∀f:F[X],(specialize q z).eval f=0→(specialize (fleck q) z).eval f≠0:=by
 rw[cert,Polynomial.map_mul,Polynomial.map_mul] at hc
 obtain⟨h,hb⟩:=mul_ne_zero_iff.mp hc
 obtain⟨hm,hy⟩:=mul_ne_zero_iff.mp h
 have he':(specialize q z).natDegree=m:=by
  apply le_antisymm (natDegree_map_le.trans_eq he)
  apply le_natDegree_of_ne_zero
  rw[coeff_map]
  exact hm
 have hp:0< m:=by
  exact hpos
 have hi:=IsFractionRing.injective F[X] L₀
 refine⟨he',(sep_test η hi he' hp).mp ?_,fun f hf=>
  eval_ne_test η hi he' hp (natDegree_map_le.trans ((byCoeff_le _ _).trans_eq he)) ?_ hf⟩
 · rw[specialize,derivative_map,resultant_map_map]
   exact hy
 simp only[specialize,resultant_map_map]
 exact hb
end Koala73.Polar
end
end
end GroupLegacyPart188
section GroupLegacyPart189
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable{F:Type*} [Field F]
local notation "η" => algebraMap (Polynomial F) (FractionRing (Polynomial F))
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
local notation "π₁" => (mapRingHom η)
open Koala73.Square
variable{r H e g:ℕ}{P:Polynomial (Polynomial (Polynomial F))}{R S:Polynomial (Polynomial F)}
variable{m p d n E:ℕ}{q b:Polynomial (Polynomial (Polynomial F))}{s S:Finset F}
local notation "L₀" => FractionRing (Polynomial F)
local notation "τ" => algebraMap (Polynomial L₀) (FractionRing (Polynomial L₀))
variable[Fintype F][CharP F p]{U:F[X]}
def board(m:ℕ)(S:Finset F)(U:F[X])(q:Aj):=
 seed m ((nodes S).map C) (U.map C) q
def motion(m:ℕ)(S:Finset F)(U:F[X])(q:Aj):=
 extra m ((nodes S).map C) (U.map C) q (speed F)
theorem seed_eq{K:Type*} [Field K](l u:K[X])(q:Polynomial (Polynomial K)):
  seed m l u q=bare m l u q:=rfl
theorem extra_eq{K:Type*} [Field K](l u:K[X])(q:Polynomial (Polynomial K))
  (D:Derivation ℤ K K):extra m l u q D=response m l u q D:=rfl
omit [Fintype F] [CharP F p] in
theorem carried{K:Type*} [Field K][CharP K p][Algebra.EssFiniteType ℤ K[X]]
  (φ:F[X] →+* K)(hi:Function.Injective φ)
  (D:Derivation ℤ K K)(hD:∀x,D (φ x)=φ (speed F x))
  (hf:m<p)(he:q.natDegree=m)(hm:0< m)
  (hy:resultant q (derivative q) m m≠0)
  (hn:P≠0)(hd:P.content.natDegree<p)
  (hp:P=board m S U q)(i:ℕ):
  P.content.map φ∣((motion m S U q).coeff i).map φ:=by
 let ι:=φ.comp (C:F →+* Polynomial F)
 have hm₁:Function.Injective (mapRingHom φ):=Polynomial.map_injective φ hi
 have htn:P.content.map φ≠0:=fun h=>hn
  (content_eq_zero_iff.mp (hm₁ (h.trans (Polynomial.map_zero φ).symm)))
 have hs:((q.map (mapRingHom φ)).map (algebraMap K[X] (FractionRing K[X]))).Separable:=by
  apply(sep_test _ (IsFractionRing.injective _ _)
   ((natDegree_map_eq_of_injective hm₁ q).trans he) hm).mp
  rw[derivative_map,resultant_map_map,ne_eq,map_eq_zero_iff _ hm₁]
  exact hy
 have hz:∀x,D (ι x)=0:=by
  intro x
  change D (φ (C x))=0
  rw[hD,speed_eq,derivative_C,map_zero]
 have hr (j:ℕ):P.content.map φ ∣
   (bare m (nodes (S.image ι)) (U.map ι) (q.map (mapRingHom φ))).coeff j:=by
  have ht:=_root_.map_dvd (mapRingHom φ) (content_dvd_coeff (p:=P) j)
  change P.content.map φ∣(P.coeff j).map φ at ht
  have hk:(P.map (mapRingHom φ)).coeff j=(P.coeff j).map φ:=coeff_map _ _
  rw[←hk] at ht
  have hw:P.map (mapRingHom φ)=bare m (nodes (S.image ι)) (U.map ι) (q.map (mapRingHom φ)):=by
   rw[hp,board,seed_map,Polynomial.map_map,Polynomial.map_map,nodes_map,seed_eq]
  rw[hw] at ht
  exact ht
 have hu:=universal hf hs
  ((natDegree_map_eq_of_injective hm₁ q).trans he) hm (fixed_lift hz) htn
   (natDegree_map_le.trans_lt hd) hr i
 have hw:(motion m S U q).map (mapRingHom φ) =
   response m (nodes (S.image ι)) (U.map ι) (q.map (mapRingHom φ)) D:=by
  rw[motion,extra_map φ hD,Polynomial.map_map,Polynomial.map_map,nodes_map,extra_eq]
 rw[←hw,coeff_map] at hu
 exact hu
theorem shift_alg{R:Type*} [CommRing R]{a b:Algebra ℤ R}
  (h: @Algebra.EssFiniteType ℤ R _ _ a): @Algebra.EssFiniteType ℤ R _ _ b:=by
 rw[Subsingleton.elim b a]
 exact h
theorem flow(hf:m<p)(he:q.natDegree=m)(hm:0< m)
  (hy:resultant q (derivative q) m m≠0)
  (hn:P≠0)(hd:P.content.natDegree<p)
  (hp:P=board m S U q)(i:ℕ):
  P.content.map η∣((motion m S U q).coeff i).map η:=by
 have hsm:Algebra.FormallySmooth F[X] L₀:=
  .of_isLocalization (nonZeroDivisors F[X])
 obtain⟨D,hD⟩:=prolong L₀ (speed F)
 have hft:Algebra.EssFiniteType ℤ (Polynomial L₀):=has_type_generic (F:=F)
 exact @carried F _ P m p q S U L₀ _ inferInstance (shift_alg hft) η (IsFractionRing.injective _ _) D hD hf he hm hy hn hd hp i
end Koala73.Polar
end
end
end GroupLegacyPart189
section GroupLegacyPart190
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable{F:Type*} [Field F]
local notation "η" => algebraMap (Polynomial F) (FractionRing (Polynomial F))
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
local notation "π₁" => (mapRingHom η)
open Koala73.Square
variable{r H e g:ℕ}{P:Polynomial (Polynomial (Polynomial F))}{R S:Polynomial (Polynomial F)}
variable{m p d n E:ℕ}{q b:Polynomial (Polynomial (Polynomial F))}{s S:Finset F}
local notation "L₀" => FractionRing (Polynomial F)
local notation "τ" => algebraMap (Polynomial L₀) (FractionRing (Polynomial L₀))
variable{U:F[X]}{z:F}
theorem read_board:
  specialize (board m S U q) z=bare m (nodes S) U (specialize q z):=by
 simp only[board,specialize,seed_map,fixed_desc,seed_eq]
theorem read_motion:
  specialize (motion m S U q) z =
   probe m m (nodes S) U (specialize q z) (derivative (specialize q z))
    (byCoeff (speed F) (specialize q z)) (specialize (fleck q) z):=by
 have hd (p:Polynomial (Polynomial F)):
   speed F (mapRingHom (evalRingHom z) p)=mapRingHom (evalRingHom z) (speed F[X] p):=by
  rw[speed_eq,speed_eq,coe_mapRingHom,derivative_map]
 simp only[specialize,motion,extra,probe_map,coe_mapRingHom,fixed_desc,derivative_map,
  byCoeff_commute hd,fleck]
theorem due[Fintype F][CharP F p]{f:F[X]}{T:Finset F}
  (hf:m<p)(he:q.natDegree=m)(hm:0< m)
  (hy:resultant q (derivative q) m m≠0)
  (hd:P.content.natDegree<p)
  (hp:P=board m S U q)(hc:(cert q m).map (evalRingHom z)≠0)
  (ht:T⊆S)(hu:∀x∈T,f.eval x=U.eval x)
  (hz:(specialize q z).eval f=0)
  (hi:((specialize (fleck q) z).eval f).natDegree ≤
    ((derivative (specialize q z)).eval f).natDegree+d):
  specialize P.primPart z≠0∧T.card≤(specialize P.primPart z).content.natDegree+d:=by
 obtain⟨h₁,h₂,h₃⟩:=spec_deg he hm hc
 have hk:specialize P z≠0:=by
  rw[hp,read_board,←seed_eq]
  exact seed_ne h₁ hm (nodes_ne S) h₂
 have hn:P≠0:=fun h=>hk (by rw[h,specialize,Polynomial.map_zero])
 have ht':=split_at P z
 rw[ht'] at hk
 obtain⟨hG,hP⟩:=mul_ne_zero_iff.mp hk
 have hg:=C_ne_zero.mp hG
 have hft:=has_type (F:=F)
 refine⟨hP,charge_one (r:=specialize (fleck q) z) h₁ hm h₂ ht hu hz
  (natDegree_map_le.trans ((byCoeff_le _ _).trans_eq he)) (h₃ f hz) hi hg hP ?_ ?_⟩
 · rw[←ht',hp,read_board]
 intro i
 rw[←read_motion,specialize,coeff_map]
 exact split_dvd _ _ _ hg (flow hf he hm hy hn hd hp i)
end Koala73.Polar
end
end
end GroupLegacyPart190
section GroupLegacyPart191
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit false
set_option maxHeartbeats 225000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable{F:Type*} [Field F]
local notation "η" => algebraMap (Polynomial F) (FractionRing (Polynomial F))
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
local notation "π₁" => (mapRingHom η)
open Koala73.Square
variable{r H e g:ℕ}{P:Polynomial (Polynomial (Polynomial F))}{R S:Polynomial (Polynomial F)}
variable{m p d n E:ℕ}{q b:Polynomial (Polynomial (Polynomial F))}{s S:Finset F}
local notation "L₀" => FractionRing (Polynomial F)
local notation "τ" => algebraMap (Polynomial L₀) (FractionRing (Polynomial L₀))
variable{U:F[X]}{M A:ℕ}{f:F→F[X]}
def priceTag(M e g:ℕ):=2*e*(2*M)+(4*M+1)*g
structure Instance(S:Finset F) (U:F[X]) (f:F→F[X])
  (s:Finset F)(A d:ℕ):Prop where
 diff:Set.InjOn f ↑s
 deg:∀z∈s,(f z).natDegree≤d
 rich:∀z∈s, ∃T⊆S,A≤T.card∧ ∀x∈T,(f z).eval x=U.eval x
structure Cap(F:Type*) [Field F] [Fintype F] (p M n E e:ℕ):Prop where
 fac:M<p
 expr:M*(n+E)+M*E≤e
 characteristic:e<p
 large:e*(2*M)<Fintype.card F
def Rooted(q:Aj)(s:Finset F)(f:F→F[X]):=
 ∀z∈s,(specialize q z).eval (f z)=0
def Top(q:Aj)(s:Finset F)(f:F→F[X])(d:ℕ):=
 ∀z∈s,(cert q q.natDegree).map (evalRingHom z)≠0 →
  ((specialize (fleck q) z).eval (f z)).natDegree ≤
  ((derivative (specialize q z)).eval (f z)).natDegree+d
variable[Fintype F][CharP F p]
theorem bill(hc:Cap F p M n E e)(hn:S.card≤n)(hu:U.natDegree≤n)
  (ht:Instance S U f s A d)(hr:Rooted q s f)
  (he:q.natDegree=m)(hm:0< m)(hM:m≤M)
  (hx:∀i,(q.coeff i).natDegree≤E)(hz:∀i,narrow (q.coeff i) H)
  (hy:resultant q (derivative q) m m≠0)(hb:resultant q (fleck q) m m≠0)
  (hi:Top q s f d):s.card*(A-d)≤priceTag M e (A-d)*H:=by
 let P:=board m S U q
 let v:=fun z:F=>(cert q m).map (evalRingHom z)=0
 let a:=s.filter v
 let b:=s.filter fun z=> ¬v z
 have ha:a.card≤(4*M+1)*H:=
  ((cert_narrow hz).few (cert_ne he hm hy hb) s).trans
   (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hM) _))
 have hp:b.card*(A-d)≤2*e*(2*M*H):=by
  by_cases hv:b.Nonempty
  · obtain⟨z,hz'⟩:=hv
    have hz₀:(cert q m).map (evalRingHom z)≠0:=(mem_filter.mp hz').2
    obtain⟨hdeg,hsep,_⟩:=spec_deg he hm hz₀
    have hP:P≠0:=by
     have hw:specialize P z≠0:=by
      rw[show P=board m S U q from rfl,read_board,←seed_eq]
      exact seed_ne (U:=U) hdeg hm (nodes_ne S) hsep
     exact fun h=>hw (by rw[h,specialize,Polynomial.map_zero])
    have hPx (i:ℕ):(P.coeff i).natDegree≤e:=
     (seed_deg (m:=m) (q:=q) (n:=n) (e:=E) (A:=Polynomial F) (l:=(nodes S).map C) (U:=U.map C)
      (natDegree_map_le.trans ((nodes_deg S).le.trans hn))
      (natDegree_map_le.trans hu) hx i).trans
      ((Nat.add_le_add (Nat.mul_le_mul_right (n+E) hM) (Nat.mul_le_mul_right E hM)).trans hc.expr)
    have hPz (i:ℕ):narrow (P.coeff i) (2*M*H):=
     ((Size.deg F).lift.lift.up
      (seed_height (m:=m) (H:=H) (q:=q) (Size.deg F) (constant_height (nodes S)) (constant_height U) hz)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hM))) i
    obtain⟨hd,hx',hz''⟩:=split_bounds hP hPx hPz
    have hww:P.primPart.natDegree≤2*M:=by
     rw[natDegree_primPart]
     exact(seed_width (m:=m) (q:=q) (l:=(nodes S).map C) (U:=U.map C)).trans (Nat.mul_le_mul_left 2 hM)
    apply total (isPrimitive_primPart P) hx' hz''
     ((Nat.mul_le_mul_left e hww).trans_lt hc.large)
    intro w hw
    obtain⟨hw',hc'⟩:=mem_filter.mp hw
    obtain⟨T,hT,hA,ht'⟩:=ht.rich w hw'
    obtain⟨h₁,h₂⟩:=due (hM.trans_lt hc.fac) he hm hy
     (hd.trans_lt hc.characteristic) (show P=board m S U q from rfl) (z:=w) hc'
     hT ht' (hr w hw') (hi w hw' (by rwa[he]))
    exact⟨h₁,Nat.sub_le_iff_le_add.mpr (hA.trans h₂)⟩
  simp[not_nonempty_iff_eq_empty.mp hv]
 have hcard:a.card+b.card=s.card:=card_filter_add_card_filter_not ..
 rw[←hcard,add_mul,add_comm,priceTag,add_mul]
 exact Nat.add_le_add (by rwa[mul_assoc (2*e)]) (by
  rw[mul_right_comm]
  exact Nat.mul_le_mul_right _ ha)
end Koala73.Polar
end
end
end GroupLegacyPart191
section GroupLegacyPart192
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable{F:Type*} [Field F]
local notation "η" => algebraMap (Polynomial F) (FractionRing (Polynomial F))
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
local notation "π₁" => (mapRingHom η)
open Koala73.Square
variable{r H e g:ℕ}{P:Polynomial (Polynomial (Polynomial F))}{R S:Polynomial (Polynomial F)}
variable{m p d n E:ℕ}{q b:Polynomial (Polynomial (Polynomial F))}{s S:Finset F}
local notation "L₀" => FractionRing (Polynomial F)
local notation "τ" => algebraMap (Polynomial L₀) (FractionRing (Polynomial L₀))
variable{M A:ℕ}{U:F[X]}{f:F→F[X]}{c z:F}
theorem Instance.move(h:Instance S U f s A d)(hc:c∉S):
  ∃S':Finset F, ∃U':F[X],S'.card=S.card∧U'.natDegree≤S.card ∧
   Instance S' U' (fun z=>warp d c (f z)) s A d:=by
 let x:=fun t:F=>(t-c)⁻¹
 have hi:Function.Injective x:=by
  intro u v huv
  exact sub_left_inj.mp (inv_injective huv)
 let w:=fun t=>(U.eval t)/((t-c)^d)
 let u:=Lagrange.interpolate S x w
 refine⟨S.image x,u,card_image_of_injective _ hi,?_,?_,fun z hz=>
  warp_deg (h.deg z hz),?_⟩
 · by_cases he:u=0
   · simp[he]
   exact((natDegree_lt_iff_degree_lt he).mpr (Lagrange.degree_interpolate_lt w hi.injOn)).le
 · intro z hz y hy he
   exact h.diff hz hy (warp_inj _ _ he)
 intro z hz
 obtain⟨T,hT,ht,ha⟩:=h.rich z hz
 refine⟨T.image x,image_mono x hT,by rwa[card_image_of_injective _ hi],?_⟩
 intro a ha'
 obtain⟨t,h₁,rfl⟩:=mem_image.mp ha'
 have htc:t≠c:=by intro he;exact hc (he ▸ hT h₁)
 rw[show u=Lagrange.interpolate S x w from rfl,Lagrange.eval_interpolate_at_node w hi.injOn (hT h₁)]
 apply(eq_div_iff (pow_ne_zero d (sub_ne_zero.mpr htc))).mpr
 exact(warp_at (h.deg z hz) htc).trans (ha t h₁)
theorem Fit.fleck_ok(h:Fit q E d):Fit (fleck q) E d:=by
 intro i hi
 rw[fleck,byCoeff_at] at hi ⊢
 exact(Nat.add_le_add_right (byCoeff_le _ _) _).trans
  (h i (fun hz=>hi (by rw[hz,map_zero])))
theorem spec_shift:
  specialize (shift E d (C c) q) z=shift E d c (specialize q z):=by
 rw[specialize,shift_map,coe_evalRingHom,eval_C]
 rfl
theorem Rooted.move(h:Rooted q s f)(hw:Fit q E d)
  (hd:∀z∈s,(f z).natDegree≤d)(c:F):
  Rooted (shift E d (C c) q) s (fun z=>warp d c (f z)):=by
 intro z hz
 have hk:Fit (specialize q z) E d:=hw.mapping (evalRingHom z)
 rw[spec_shift,hk.eval_shift (hd z hz),h z hz,warp_zero]
theorem dy_not_zero{v:Bi}{a:F[X]}(hs:(v.map η).Separable)
  (ha:v.eval a=0):(derivative v).eval a≠0:=by
 have hv:(v.map η).eval (η a)=0:=by rw[eval_map,eval₂_at_apply,ha,map_zero]
 have h:=eval_ne_in (show IsCoprime (v.map η) (derivative (v.map η)) from hs) hv
 rwa[derivative_map,eval_map,eval₂_at_apply,ne_eq,map_eq_zero_iff _ (IsFractionRing.injective _ _)] at h
end Koala73.Polar
end
end
end GroupLegacyPart192
section GroupLegacyPart193
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit false
set_option maxHeartbeats 310000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable{F:Type*} [Field F]
local notation "η" => algebraMap (Polynomial F) (FractionRing (Polynomial F))
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
local notation "π₁" => (mapRingHom η)
open Koala73.Square
variable{r H e g:ℕ}{P:Polynomial (Polynomial (Polynomial F))}{R S:Polynomial (Polynomial F)}
variable{m p d n E:ℕ}{q b:Polynomial (Polynomial (Polynomial F))}{s S:Finset F}
local notation "L₀" => FractionRing (Polynomial F)
local notation "τ" => algebraMap (Polynomial L₀) (FractionRing (Polynomial L₀))
variable{M A:ℕ}{U:F[X]}{f:F→F[X]}{c z:F}
def slope(q:Aj)(f:F→F[X])(z:F):=(derivative (specialize q z)).eval (f z)
theorem make_top(h:Fit q E d)(hm:0<q.natDegree)
  (ht:Rooted q s f)(hd:∀z∈s,(f z).natDegree≤d)
  (hc:∀z∈s,slope q f z≠0→(slope q f z).eval c≠0):
  Top (shift E d (C c) q) s (fun z=>warp d c (f z)) d:=by
 intro z hz he
 have hh:Fit (specialize q z) E d:=h.mapping (evalRingHom z)
 have h':=h.shifting (C c)
 have hf:Fit (specialize (fleck (shift E d (C c) q)) z) E d:=
  h'.fleck_ok.mapping (evalRingHom z)
 refine(hf.eval_le (warp_deg (hd z hz))).trans ?_
 have hnd:=(shift_deg (q:=q) (c:=C c) (E:=E) (d:=d)).symm
 obtain⟨_,hs,_⟩:=spec_deg rfl (hm.trans_eq hnd) he
 have hn:=dy_not_zero hs ((ht.move h hd c) z hz)
 rw[spec_shift,hh.eval_dy (hd z hz)] at hn
 rw[spec_shift]
 exact hh.top_deg (hd z hz) (hc z hz (fun hx=>hn (by rw[←slope,hx,warp_zero])))
variable[Fintype F][CharP F p]
theorem flat_bill(hc:Cap F p M n E e)(hn:S.card≤n)
  (ht:Instance S U f s A d)(hr:Rooted q s f)
  (he:q.natDegree=m)(hm:0< m)(hM:m≤M)
  (hx:Fit q E d)(hz:∀i,narrow (q.coeff i) H)
  (hy:resultant q (derivative q) m m≠0)(hb:resultant q (fleck q) m m≠0)
  (hcard:n+4*M*E+s.card*E<Fintype.card F):
  s.card*(A-d)≤priceTag M e (A-d)*H:=by
 let t:=resultant q (derivative q) m m*resultant q (fleck q) m m
 have ht':t.natDegree≤4*M*E:=by
  let v:=Size.deg F[X]
  have hq:v.lift.ok q E:=hx.limit
  have h₁:=v.res m m hq (v.der_ok hq)
  have h₂:=v.res m m hq (show v.lift.ok (fleck q) E from hx.fleck_ok.limit)
  apply le_trans (v.mul h₁ h₂)
  rw[show m*E+m*E+(m*E+m*E)=4*m*E by ring]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hM)
 have hw (z:F) (hz:z∈s):(slope q f z).natDegree≤E:=by
  have hk:Fit (specialize q z) E d:=hx.mapping (evalRingHom z)
  exact(hk.dy.eval_le (ht.deg z hz)).trans (Nat.sub_le _ _)
 obtain⟨c,hcs,hc₁,hc₂⟩:=choose_point t (s:=s) (slope q f) (mul_ne_zero hy hb)
  ht' hw (S:=S) (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn _) _) hcard)
 obtain⟨S',U',hS',hU',htm⟩:=ht.move hcs
 have hp:(speed F) (C c)=0:=by rw[speed_eq,derivative_C]
 have hv:=(hx.shifting (C c)).limit
 have hz':∀i,narrow ((shift E d (C c) q).coeff i) H:=
  (Size.deg F).shift_ok (q:=q) (E:=E) (d:=d) (c:=C c) (natDegree_C _).le hz
 dsimp only[t] at hc₁
 rw[eval_mul] at hc₁
 refine bill hc (hS'.le.trans hn) (hU'.trans hn) htm (hr.move hx ht.deg c)
  (shift_deg.trans he) hm hM hv hz' ?_ ?_
  (make_top hx (hm.trans_eq he.symm) hr ht.deg hc₂)
 · intro h
   apply(left_ne_zero_of_mul hc₁)
   rw[←shift_sep (c:=C c) hx,h,eval_zero]
 intro h
 apply(right_ne_zero_of_mul hc₁)
 rw[fleck,←shift_check hx hp]
 rw[fleck] at h
 rw[h,eval_zero]
end Koala73.Polar
end
end
end GroupLegacyPart193
section GroupLegacyPart194
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable{F:Type*} [Field F]
local notation "η" => algebraMap (Polynomial F) (FractionRing (Polynomial F))
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
local notation "π₁" => (mapRingHom η)
open Koala73.Square
variable{r H e g:ℕ}{P:Polynomial (Polynomial (Polynomial F))}{R S:Polynomial (Polynomial F)}
variable{m p d n E:ℕ}{q b:Polynomial (Polynomial (Polynomial F))}{s S:Finset F}
local notation "L₀" => FractionRing (Polynomial F)
local notation "τ" => algebraMap (Polynomial L₀) (FractionRing (Polynomial L₀))
variable{M A:ℕ}{U:F[X]}{f:F→F[X]}{c z:F}
theorem constant_label(hn:q≠0)(hm:q.natDegree=0)
  (hr:Rooted q s f):s.card≤highZ q:=by
 let g:=q.coeff 0
 have hg:g≠0:=by
  intro h
  exact hn ((eq_C_of_natDegree_eq_zero hm).trans ((congrArg C h).trans (map_zero C)))
 by_contra! h
 apply hg
 apply(highZ_le.mp (le_refl (highZ q)) 0).zero h
 intro z hz
 have ht:=hr z hz
 rw[eq_C_of_natDegree_eq_zero hm,specialize,Polynomial.map_C,eval_C] at ht
 exact ht
theorem fixed_coeff(h:highZ q=0)(i j:ℕ):
  (q.coeff i).coeff j=C (((q.coeff i).coeff j).coeff 0):=
 eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (highZ_le.mp h.le i j))
theorem eq_at(h:highZ q=0)(z:F):specialize q z=specialize q 0:=by
 ext i j:4
 simp only[specialize,coeff_map,coe_mapRingHom,coe_evalRingHom]
 rw[fixed_coeff h,eval_C,eval_C]
theorem fixed_label(hn:q≠0)(hm:highZ q=0)
  (ht:Instance S U f s A d)(hr:Rooted q s f):s.card≤q.natDegree:=by
 have hk:specialize q 0≠0:=by
  intro h
  apply hn
  ext i j:4
  have hv:=congrArg (fun v:Bi=>(v.coeff i).coeff j) h
  simp only[specialize,coeff_map,coe_mapRingHom,coe_evalRingHom,coeff_zero] at hv
  rw[coeff_zero,coeff_zero,fixed_coeff hm]
  rw[fixed_coeff hm,eval_C] at hv
  rw[hv,map_zero]
 have hd:s.card≤(specialize q 0).roots.toFinset.card:=by
  apply card_le_card_of_injOn f _ ht.diff
  intro z hz
  apply Multiset.mem_toFinset.mpr
  apply(mem_roots hk).mpr
  rw[←eq_at hm z]
  exact hr z hz
 exact hd.trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le))
theorem Instance.subset{t:Finset F}(ht:Instance S U f s A d)(hs:t⊆s):
  Instance S U f t A d where
 diff:=ht.diff.mono hs
 deg:=fun z hz=>ht.deg z (hs hz)
 rich:=fun z hz=>ht.rich z (hs hz)
theorem Instance.relabel(ht:Instance S U f s A d)(u:F→F)(hi:Function.Injective u):
  Instance S U (f ∘ Function.invFun u) (s.image u) A d where
 diff:=by
  intro x hx y hy
  obtain⟨z,hz,rfl⟩:=mem_image.mp hx
  obtain⟨w,hw,rfl⟩:=mem_image.mp hy
  simp only[Function.comp_apply,Function.leftInverse_invFun hi _]
  exact fun he=>congrArg u (ht.diff hz hw he)
 deg:=by
  intro x hx
  obtain⟨z,hz,rfl⟩:=mem_image.mp hx
  rw[Function.comp_apply,Function.leftInverse_invFun hi]
  exact ht.deg z hz
 rich:=by
  intro x hx
  obtain⟨z,hz,rfl⟩:=mem_image.mp hx
  simp only[Function.comp_apply,Function.leftInverse_invFun hi _]
  exact ht.rich z hz
end Koala73.Polar
end
end
end GroupLegacyPart194
section GroupLegacyPart195
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit false
set_option maxHeartbeats 190000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable{F:Type*} [Field F]
local notation "η" => algebraMap (Polynomial F) (FractionRing (Polynomial F))
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
local notation "π₁" => (mapRingHom η)
open Koala73.Square
variable{r H e g:ℕ}{P:Polynomial (Polynomial (Polynomial F))}{R S:Polynomial (Polynomial F)}
variable{m p d n E:ℕ}{q b:Polynomial (Polynomial (Polynomial F))}{s S:Finset F}
local notation "L₀" => FractionRing (Polynomial F)
local notation "τ" => algebraMap (Polynomial L₀) (FractionRing (Polynomial L₀))
variable{M A:ℕ}{U:F[X]}{f:F→F[X]}{c z:F}
variable[CharP F p]
local notation "ι" => (AlgHom.toRingHom (expand F p))
theorem pull_back(h:fleck q=0)(hp:p≠0):
  ∃b:Aj,b.map (mapRingHom ι)=q:=by
 rw[←mem_lifts,lifts_iff_coeff_lifts]
 intro i
 change ∃a:Bi,a.map ι=q.coeff i
 rw[←mem_lifts,lifts_iff_coeff_lifts]
 intro j
 have ht:=congrArg (fun v:Aj=>(v.coeff i).coeff j) h
 change ((fleck q).coeff i).coeff j=((0:Aj).coeff i).coeff j at ht
 rw[fleck,byCoeff_at,byCoeff_at,speed_eq,coeff_zero,coeff_zero] at ht
 exact⟨contract p _,expand_contract p ht hp⟩
omit [CharP F p] in
theorem pull_eval(hb:b.map (mapRingHom ι)=q)(z:F):
  specialize b (z^p)=specialize q z:=by
 ext i j:4
 simp only[←hb,specialize,coeff_map,coe_mapRingHom,coe_evalRingHom]
 exact(expand_eval p _ _).symm
omit [CharP F p] in
theorem pull_cost(hb:b.map (mapRingHom ι)=q)(hp:1<p)
  (h:0<highZ q):highZ b<highZ q:=by
 have hl:highZ b≤highZ q/p:=by
  apply highZ_le.mpr
  intro i j
  apply(Nat.le_div_iff_mul_le (by omega:0<p)).mpr
  have he:=highZ_le.mp (le_refl (highZ q)) i j
  conv at he=>lhs;rw[←hb,coeff_map,coe_mapRingHom,coeff_map]
  exact(natDegree_expand p ((b.coeff i).coeff j)).ge.trans he
 exact hl.trans_lt (Nat.div_lt_self h hp)
omit [CharP F p] in
theorem pull_fit(hb:b.map (mapRingHom ι)=q)(hp:0<p)
  (h:Fit q E d):Fit b E d∧b.natDegree=q.natDegree:=by
 have hi:Function.Injective ι:=expand_injective hp
 have hi':Function.Injective (mapRingHom ι):=Polynomial.map_injective _ hi
 rw[←hb] at h ⊢
 refine⟨?_,(natDegree_map_eq_of_injective hi' _).symm⟩
 intro i ht
 have hv:(b.map (mapRingHom ι)).coeff i≠0:=by
  rw[coeff_map,coe_mapRingHom]
  exact(Polynomial.map_ne_zero_iff hi).mpr ht
 have hu:=h i hv
 rwa[coeff_map,coe_mapRingHom,natDegree_map_eq_of_injective hi] at hu
end Koala73.Polar
end
end
end GroupLegacyPart195
section GroupLegacyPart196
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit false
set_option maxHeartbeats 210000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable{F:Type*} [Field F]
local notation "η" => algebraMap (Polynomial F) (FractionRing (Polynomial F))
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
local notation "π₁" => (mapRingHom η)
open Koala73.Square
variable{r H e g:ℕ}{P:Polynomial (Polynomial (Polynomial F))}{R S:Polynomial (Polynomial F)}
variable{m p d n E:ℕ}{q b:Polynomial (Polynomial (Polynomial F))}{s S:Finset F}
local notation "L₀" => FractionRing (Polynomial F)
local notation "τ" => algebraMap (Polynomial L₀) (FractionRing (Polynomial L₀))
variable{M A:ℕ}{U:F[X]}{f:F→F[X]}{c z:F}
theorem test_irred{D:Type*} [CommRing D][IsDomain D][IsGCDMonoid D]
  {v w:D[X]}(hv:Irreducible v)(hm:0<v.natDegree)
  (hw:w.natDegree≤v.natDegree)(h:¬v∣w):
  resultant v w v.natDegree v.natDegree≠0:=by
 let L:=FractionRing D
 let ρ:=algebraMap D L
 have hp:=hv.isPrimitive hm.ne'
 have hi:=(hp.irreducible_iff_irreducible_map_fraction_map (K:=L)).mp hv
 apply(via_map ρ (IsFractionRing.injective D L) rfl hm hw).mpr
 exact hi.coprime_iff_not_dvd.mpr (fun ht=>
  h (hp.dvd_of_fraction_map_dvd_fraction_map (K:=L) ht))
theorem test_y[CharP F p](hq:Irreducible q)(hm:0<q.natDegree)
  (hp:q.natDegree<p):resultant q (derivative q) q.natDegree q.natDegree≠0:=by
 have hlt:=natDegree_derivative_lt hm.ne'
 apply test_irred hq hm hlt.le
 intro hd
 have hz:derivative q≠0:=by
  intro h
  have ht:=coeff_derivative q (q.natDegree-1)
  rw[h,coeff_zero,Nat.sub_add_cancel hm,coeff_natDegree,←Nat.cast_add_one,
   Nat.sub_add_cancel hm] at ht
  exact Nat.not_dvd_of_pos_of_lt hm hp ((CharP.cast_eq_zero_iff (Polynomial (Polynomial F)) p _).mp
   ((mul_eq_zero.mp ht.symm).resolve_left (leadingCoeff_ne_zero.mpr hq.ne_zero)))
 exact not_le.mpr hlt (natDegree_le_of_dvd hd hz)
theorem fleck_lt(h:fleck q≠0):highZ (fleck q)<highZ q:=by
 have hk:=highZ_le.mp (le_refl (highZ q))
 have hm:0<highZ q:=by
  by_contra! he
  apply h
  ext i j:4
  rw[fleck,byCoeff_at,byCoeff_at,speed_eq,coeff_zero,coeff_zero]
  rw[eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero ((hk i j).trans he)),derivative_C]
 suffices highZ (fleck q)≤highZ q-1 by omega
 apply highZ_le.mpr
 intro i j
 rw[fleck,byCoeff_at,byCoeff_at,speed_eq]
 exact(natDegree_derivative_le _).trans (Nat.sub_le_sub_right (hk i j) 1)
theorem test_z(hq:Irreducible q)(hm:0<q.natDegree)(hz:fleck q≠0):
  resultant q (fleck q) q.natDegree q.natDegree≠0:=by
 apply test_irred hq hm (byCoeff_le _ _)
 rintro ⟨a,ha⟩
 have h:a≠0:=by intro hn;rw[hn,mul_zero] at ha;exact hz ha
 have ht:=fleck_lt hz
 rw[fleck,ha,highZ_mul hq.ne_zero h] at ht
 omega
end Koala73.Polar
end
end
end GroupLegacyPart196
section GroupLegacyPart197
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit false
set_option maxHeartbeats 330000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable{F:Type*} [Field F]
local notation "η" => algebraMap (Polynomial F) (FractionRing (Polynomial F))
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
local notation "π₁" => (mapRingHom η)
open Koala73.Square
variable{r H e g:ℕ}{P:Polynomial (Polynomial (Polynomial F))}{R S:Polynomial (Polynomial F)}
variable{m p d n E:ℕ}{q b:Polynomial (Polynomial (Polynomial F))}{s S:Finset F}
local notation "L₀" => FractionRing (Polynomial F)
local notation "τ" => algebraMap (Polynomial L₀) (FractionRing (Polynomial L₀))
variable{M A:ℕ}{U:F[X]}{f:F→F[X]}{c z:F}
variable[Fintype F]
def Pays(M n E e A d:ℕ)(S:Finset F)(U:F[X])(q:Aj):Prop:=
 q≠0→ q.natDegree≤M→Fit q E d →
  ∀{s:Finset F} {f:F→F[X]},Instance S U f s A d→Rooted q s f →
   n+4*M*E+s.card*E<Fintype.card F →
   s.card*(A-d)≤priceTag M e (A-d)*highZ q+q.natDegree*(A-d)
theorem pay_const(hm:q.natDegree=0):Pays M n E e A d S U q:=by
 intro hn _ _ s f _ hr _
 have hv:=constant_label hn hm hr
 apply le_trans (Nat.mul_le_mul_right _ hv)
 rw[mul_comm]
 apply le_trans _ (Nat.le_add_right _ _)
 apply Nat.mul_le_mul_right
 rw[priceTag]
 exact le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) (Nat.le_add_left _ _)
theorem pay_fixed(hm:highZ q=0):Pays M n E e A d S U q:=by
 intro hn _ _ s f ht hr _
 exact(Nat.mul_le_mul_right _ (fixed_label hn hm ht hr)).trans (Nat.le_add_left _ _)
theorem pay_mul(hb:Pays M n E e A d S U b)(hq:Pays M n E e A d S U q):
  Pays M n E e A d S U (b*q):=by
 intro hn hM hw s f ht hr hcard
 obtain⟨hb',hq'⟩:=mul_ne_zero_iff.mp hn
 rw[natDegree_mul hb' hq'] at hM ⊢
 let P₁:=fun z=>(specialize b z).eval (f z)=0
 let a:=s.filter P₁
 let v:=s.filter fun z=> ¬P₁ z
 have ha:a⊆s:=filter_subset _ _
 have hv:v⊆s:=filter_subset _ _
 have h₁:Rooted b a f:=fun z hz=>(mem_filter.mp hz).2
 have h₂:Rooted q v f:=by
  intro z hz
  have h:=hr z (hv hz)
  rw[specialize,Polynomial.map_mul,eval_mul] at h
  exact(mul_eq_zero.mp h).resolve_left (mem_filter.mp hz).2
 have hc {t:Finset F} (hs:t⊆s):n+4*M*E+t.card*E<Fintype.card F:=
  (Nat.add_le_add_left (Nat.mul_le_mul_right E (card_le_card hs)) _).trans_lt hcard
 have h₁':=hb hb' (by omega) (hw.factor hn (dvd_mul_right _ _))
   (ht.subset ha) h₁ (hc ha)
 have h₂':=hq hq' (by omega) (hw.factor hn (dvd_mul_left _ _))
   (ht.subset hv) h₂ (hc hv)
 have hs:a.card+v.card=s.card:=card_filter_add_card_filter_not ..
 rw[←hs,add_mul,highZ_mul hb' hq',mul_add,add_mul]
 omega
theorem pay_all{H:ℕ}
  (h:∀r:Aj,Irreducible r→highZ r≤H→ Pays M n E e A d S U r)
  (hle:highZ q≤H):Pays M n E e A d S U q:=by
 induction q using WfDvdMonoid.induction_on_irreducible with
 | zero=>exact pay_const natDegree_zero
 | unit u hu=>
  apply pay_const
  obtain⟨x,_,rfl⟩:=Polynomial.isUnit_iff.mp hu
  exact natDegree_C _
 | mul a i ha hi ih=>
  rw[highZ_mul hi.ne_zero ha] at hle
  exact pay_mul (h i hi (by omega)) (ih (by omega))
end Koala73.Polar
end
end
end GroupLegacyPart197
section GroupLegacyPart198
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit false
set_option maxHeartbeats 370000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable{F:Type*} [Field F]
local notation "η" => algebraMap (Polynomial F) (FractionRing (Polynomial F))
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
local notation "π₁" => (mapRingHom η)
open Koala73.Square
variable{r H e g:ℕ}{P:Polynomial (Polynomial (Polynomial F))}{R S:Polynomial (Polynomial F)}
variable{m p d n E:ℕ}{q b:Polynomial (Polynomial (Polynomial F))}{s S:Finset F}
local notation "L₀" => FractionRing (Polynomial F)
local notation "τ" => algebraMap (Polynomial L₀) (FractionRing (Polynomial L₀))
variable{M A:ℕ}{U:F[X]}{f:F→F[X]}{c z:F}
variable[Fintype F][CharP F p][Fact p.Prime]
theorem recursive_cost(hc:Cap F p M n E e)(hn:S.card≤n)
  (hle:highZ q≤H):Pays M n E e A d S U q:=by
 induction H using Nat.strong_induction_on generalizing q with
 | ind H ih=>
  apply pay_all _ hle
  intro r hir hH
  by_cases hy:r.natDegree=0
  · exact pay_const hy
  by_cases hz:highZ r=0
  · exact pay_fixed hz
  intro hne hM hw t g ht hr hcard
  by_cases hflat:fleck r=0
  · have hp:p.Prime:=Fact.out
    obtain⟨b,hb⟩:=pull_back hflat hp.ne_zero
    have hh:=pull_cost hb hp.one_lt (Nat.pos_of_ne_zero hz)
    obtain⟨hwb,hdb⟩:=pull_fit hb hp.pos hw
    have hnb:b≠0:=by
     intro h
     rw[h,Polynomial.map_zero] at hb
     exact hne hb.symm
    let u:=frobenius F p
    have hi:Function.Injective u:=frobenius_inj F p
    have htu:=ht.relabel u hi
    have hrt:Rooted b (t.image u) (g ∘ Function.invFun u):=by
     intro z hzt
     obtain⟨x,hx,rfl⟩:=mem_image.mp hzt
     rw[Function.comp_apply,Function.leftInverse_invFun hi]
     change eval (g x) (specialize b (x^p))=0
     rw[pull_eval hb]
     exact hr x hx
    have hu:=ih (highZ b) (hh.trans_le hH) (q:=b) le_rfl hnb
     (hdb.le.trans hM) hwb htu hrt (by rwa[card_image_of_injective _ hi])
    rw[card_image_of_injective _ hi,hdb] at hu
    exact hu.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hh.le) _)
  have hm:=Nat.pos_of_ne_zero hy
  have hmp:r.natDegree<p:=
   hM.trans_lt hc.fac
  exact(flat_bill hc hn ht hr rfl hm hM hw (highZ_le.mp le_rfl)
   (test_y hir hm hmp) (test_z hir hm hflat) hcard).trans (Nat.le_add_right _ _)
theorem surface_bound(hc:Cap F p M n E e)(hn:S.card≤n)
  (ht:Instance S U f s A d)(hr:Rooted q s f)
  (hq:q≠0)(hM:q.natDegree≤M)(hx:Fit q E d)
  (hz:∀i,narrow (q.coeff i) H)
  (hcard:n+4*M*E+s.card*E<Fintype.card F):
  s.card*(A-d)≤priceTag M e (A-d)*H+M*(A-d):=by
 have h:=highZ_le.mpr hz
 have ht':=recursive_cost hc hn h hq hM hx ht hr hcard
 exact ht'.trans (Nat.add_le_add (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_right _ hM))
end Koala73.Polar
end
end
end GroupLegacyPart198
section GroupLegacyPart199
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
open Koala73.Square
variable{F:Type*} [Field F]{m n E M b s d H k w:ℕ}
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
abbrev Source(F:Type*) (M E d H:ℕ):=
 ∀i:Fin (M+1),Grid F (E-i.val*d) (H+1)
def supply(M E d H:ℕ):= ∑i:Fin (M+1),(E-i.val*d)*(H+1)
def relation(v:Source F M E d H):Aj:=
 ofFn (M+1) fun i=>poly (v i)
def bend(v:Source F M E d H)(α:Bi):Aj:=
 ofFn (M+1) fun i=>poly (v i)*α^(M-i.val)
theorem source_dim:finrank F (Source F M E d H)=supply M E d H:=by
 simp only[supply,Source,Grid,finrank_pi_fintype,finrank_self,
  sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
variable{v:Source F M E d H}
theorem relation_ne(hv:v≠0):relation v≠0:=by
 intro h
 apply hv
 funext i
 apply poly_zero
 have he:=congrArg (fun r:Aj=>r.coeff i.val) h
 change (relation v).coeff i.val=(0:Aj).coeff i.val at he
 rwa[relation,ofFn_coeff_eq_val_of_lt _ i.isLt,coeff_zero] at he
theorem relation_small:
  (relation v).natDegree≤M∧Fit (relation v) (E-1) d ∧
   ∀j,narrow ((relation v).coeff j) H:=by
 refine⟨Nat.lt_succ_iff.mp (ofFn_natDegree_lt (Nat.succ_pos M) _),?_,?_⟩
 · intro j hj
   by_cases h:j<M+1
   · rw[relation,ofFn_coeff_eq_val_of_lt _ h] at hj ⊢
     have hu:1≤E-j*d:=by
      by_contra! hz
      have he:E-j*d=0:=by omega
      have hv:(poly (v ⟨j,h⟩)).degree < ↑(E-j*d):=ofFn_degree_lt _
      rw[degree_eq_natDegree hj] at hv
      have ht:=(Nat.cast_lt (α:=WithBot ℕ)).mp hv
      omega
     have hlt:(poly (v ⟨j,h⟩)).natDegree<E-j*d:=ofFn_natDegree_lt hu _
     omega
   rw[relation,ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt h)] at hj
   exact False.elim (hj rfl)
 intro j
 by_cases h:j<M+1
 · rw[relation,ofFn_coeff_eq_val_of_lt _ h]
   exact poly_narrow (Nat.succ_pos _) _
 rw[relation,ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt h)]
 exact fun _=>by simp
theorem poly_plus{a h:ℕ}(v w:Grid F a h):
  poly (v+w)=poly v+poly w:=by
 unfold poly
 rw[←map_add]
 congr 1
 funext i
 exact map_add _ _ _
theorem poly_times{a h:ℕ}(v:Grid F a h)(x:F):
  poly (x•v)=x•poly v:=by
 ext i:2
 rw[poly,poly,AddMonoidAlgebra.coeff_smul_apply]
 by_cases hi:i<a
 · rw[ofFn_coeff_eq_val_of_lt _ hi,ofFn_coeff_eq_val_of_lt _ hi]
   exact map_smul (ofFn h) _ _
 rw[ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hi),
   ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hi),smul_zero]
end Koala73.Polar
end
end
end GroupLegacyPart199
section GroupLegacyPart200
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit false
set_option maxHeartbeats 290000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
open Koala73.Square
variable{F:Type*} [Field F]{m n E M b s d H k w:ℕ}
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable{α β:Polynomial (Polynomial F)}
def mark(v:Source F M E d H)(α β:Bi)(k:ℕ):=
 (taylor β (bend v α)).coeff k
theorem mark_sum(v:Source F M E d H):
  mark v α β k= ∑i:Fin (M+1),
   (i.val.choose k:Bi)*(poly (v i)*α^(M-i.val))*β^(i.val-k):=by
 rw[mark,taylor_coeff]
 simp only[bend,ofFn_eq_sum_monomial,map_sum,
  hasseDeriv_monomial,eval_finsetSum,eval_monomial]
theorem mark_add(v u:Source F M E d H):
  mark (v+u) α β k=mark v α β k+mark u α β k:=by
 simp only[mark_sum,Pi.add_apply,poly_plus,add_mul,mul_add,sum_add_distrib]
theorem mark_smul(v:Source F M E d H)(c:F):
  mark (c•v) α β k=c•mark v α β k:=by
 simp only[mark_sum,Pi.smul_apply,poly_times,smul_mul_assoc,mul_smul_comm,Finset.smul_sum]
theorem mark_small(v:Source F M E d H)
  (ha:narrow α w)(hb:narrow β w):narrow (mark v α β k) (H+(M-k)*w):=by
 rw[mark_sum]
 let δ:=(Size.deg F).lift
 apply δ.sum_ok
 intro i _
 by_cases hi:i.val<k
 · simp only[Nat.choose_eq_zero_of_lt hi,Nat.cast_zero,zero_mul]
   exact δ.zero _
 have hh:narrow (poly (v i)) H:=poly_narrow (Nat.succ_pos _) _
 have hk:=δ.mul (δ.mul (δ.cast_ok (i.val.choose k))
  (δ.mul hh (ha.pow (M-i.val)))) (hb.pow (i.val-k))
 have he:0+(H+(M-i.val)*w)+(i.val-k)*w=H+(M-k)*w:=by
  rw[zero_add,add_assoc,←add_mul,show M-i.val+(i.val-k)=M-k by omega]
 rw[he] at hk
 exact hk
theorem bend_eval(v:Source F M E d H)(z:F)(f:F[X]):
  (specialize (bend v α) z).eval (α.map (evalRingHom z)*f) =
   α.map (evalRingHom z)^M*(specialize (relation v) z).eval f:=by
 simp only[specialize,relation,bend,ofFn_eq_sum_monomial,Polynomial.map_sum,
  map_monomial,eval_finsetSum,eval_monomial,Finset.mul_sum,coe_mapRingHom,
  Polynomial.map_mul,Polynomial.map_pow,mul_pow]
 apply Finset.sum_congr rfl
 intro i _
 let a:=α.map (evalRingHom z)
 have ht:a^(M-i.val)*a^i.val=a^M:=by rw[←pow_add,Nat.sub_add_cancel (by omega)]
 change _*a^(M-i.val)*(a^i.val*_)=a^M*_
 rw[←mul_assoc,mul_assoc _ (a^_) (a^_),ht]
 ring
end Koala73.Polar
end
end
end GroupLegacyPart200
section GroupLegacyPart201
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit false
section
set_option maxHeartbeats 240000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
open Koala73.Square
variable{F:Type*} [Field F]{m n E M b s d H k w:ℕ}
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable{D:F[X]}{α β:Polynomial (Polynomial F)}
abbrev Target(F:Type*) (M H b s w:ℕ):=
 ∀i:Fin s,Grid F (H+(M-i.val)*w+1) ((s-i.val)*b)
def toll(M H b s w:ℕ):=
 ∑i:Fin s,(H+(M-i.val)*w+1)*((s-i.val)*b)
theorem target_dim:finrank F (Target F M H b s w)=toll M H b s w:=by
 simp only[toll,Target,Grid,finrank_pi_fintype,finrank_self,
  sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
def block(M E d H s w:ℕ)(D:F[X])(α β:Bi):
  Source F M E d H →ₗ[F] Target F M H D.natDegree s w where
 toFun v k j i:=
  (modByMonicHom (normalize (D^(s-k.val)))
   ((Bivariate.swap (mark v α β k.val)).coeff j.val)).coeff i.val
 map_add':=by
  intro v u
  funext k j i
  rw[mark_add,map_add,coeff_add,map_add,coeff_add]
  rfl
 map_smul':=by
  intro x v
  funext k j i
  rw[mark_smul,map_smul,AddMonoidAlgebra.coeff_smul_apply,map_smul,
    AddMonoidAlgebra.coeff_smul_apply]
  rfl
theorem full_mod{u h:F[X]}(hh:h≠0)
  (hc:∀i<h.natDegree,((modByMonicHom (normalize h)) u).coeff i=0):h∣u:=by
 have hmon:=monic_normalize hh
 have he:u %ₘ normalize h=0:=by
  by_contra hn
  have ht:=degree_modByMonic_lt u hmon
  rw[degree_eq_natDegree hn,degree_eq_natDegree hmon.ne_zero,natDegree_normalize] at ht
  have hk:=hc _ ((Nat.cast_lt (α:=WithBot ℕ)).mp ht)
  rw[modByMonicHom_apply,coeff_natDegree] at hk
  exact(leadingCoeff_ne_zero.mpr hn) hk
 exact(normalize_dvd_iff.mp ((modByMonic_eq_zero_iff_dvd hmon).mp he))
variable{v:Source F M E d H}
theorem read_block(hn:D≠0)(ha:narrow α w)(hb:narrow β w)
  (h:block M E d H s w D α β v=0)(hk:k<s):
  (D^(s-k)).map C∣mark v α β k:=by
 have hd:C (D^(s-k))∣Bivariate.swap (mark v α β k):=by
  rw[C_dvd_iff_dvd_coeff]
  intro j
  by_cases hj:j≤H+(M-k)*w
  · apply full_mod (pow_ne_zero _ hn)
    intro i hi
    rw[natDegree_pow] at hi
    exact congrFun (congrFun (congrFun h ⟨k,hk⟩) ⟨j,Nat.lt_succ_of_le hj⟩) ⟨i,hi⟩
  have hl:=narrow_iff.mp (mark_small (k:=k) v ha hb)
  rw[coeff_eq_zero_of_natDegree_lt (hl.trans_lt (not_le.mp hj))]
  exact dvd_zero _
 have hh:=_root_.map_dvd Bivariate.swap hd
 rw[Bivariate.swap_C] at hh
 exact(Bivariate.swap.symm_apply_apply (mark v α β k)) ▸ hh
end Koala73.Polar
end
end
section
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable{R:Type*} [CommRing R]{M i k:ℕ}
theorem flip_expand(hi:i≤M):
  (Polynomial.X+1:R[X])^(M-i) =
  ∑j∈range (i+1),C ((-1:R)^j*(i.choose j:R)) *
   (Polynomial.X^j*(Polynomial.X+1)^(M-j)):=by
 calc
  _=((-Polynomial.X:R[X])+(Polynomial.X+1))^i*(Polynomial.X+1)^(M-i):=by
   rw[show(-Polynomial.X:R[X])+(Polynomial.X+1)=1 by ring,one_pow,one_mul]
  _=_:=by
   rw[add_pow,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro j hj
   rw[mem_range] at hj
   rw[neg_pow,map_mul,map_pow,map_neg,map_one,map_natCast,
    show M-j=i-j+(M-i) by omega,pow_add]
   ring
theorem flip_choose(hi:i≤M):
  ((M-i).choose k:R)= ∑j∈range (k+1),
   ((-1:R)^j*((M-j).choose (k-j):R))*(i.choose j:R):=by
 rw[←coeff_X_add_one_pow,flip_expand hi,finsetSum_coeff]
 let c:=fun j:ℕ=>((-1:R)^j*((M-j).choose (k-j):R))*(i.choose j:R)
 trans ∑j∈range (max i k+1),if j≤k then c j else 0
 · symm
   rw[←Finset.sum_range_add_sum_Ico _ (show i+1≤ max i k+1 by omega)]
   rw[show ∑j∈Ico (i+1) (max i k+1),(if j≤k then c j else 0)=0 from
    Finset.sum_eq_zero (fun j hj=>by
     have:i<j:=(Finset.mem_Ico.mp hj).1
     simp only[c,Nat.choose_eq_zero_of_lt this,Nat.cast_zero,mul_zero,ite_self]),add_zero]
   apply Finset.sum_congr rfl
   intro j _
   rw[coeff_C_mul,coeff_X_pow_mul']
   split
   · rw[coeff_X_add_one_pow]
     dsimp[c]
     ring
   · rw[mul_zero]
 rw[←Finset.sum_range_add_sum_Ico _ (show k+1≤ max i k+1 by omega)]
 rw[show ∑j∈Ico (k+1) (max i k+1),(if j≤k then c j else 0)=0 from
   Finset.sum_eq_zero (fun j hj=>by
    have:k<j:=(Finset.mem_Ico.mp hj).1
    exact if_neg this.not_ge),add_zero]
 exact Finset.sum_congr rfl fun j hj=>if_pos (Nat.le_of_lt_succ (mem_range.mp hj))
end Koala73.Polar
end
end
end
end GroupLegacyPart201
section GroupLegacyPart202
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
open Koala73.Square
variable{F:Type*} [Field F]{m n E M b s d H k w:ℕ}
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable{w' A a p e:ℕ}{S t:Finset F}{U:F[X]}{g:F→F[X]}
variable{D:F[X]}{α β:Polynomial (Polynomial F)}{v:Source F M E d H}
def rim(v:Source F M E d H)(α β:Bi)(k:ℕ):=
 ∑i:Fin (M+1),
  ((M-i.val).choose k:Bi)*(poly (v i)*β^i.val)*α^(M-i.val-k)
theorem rim_add(v u:Source F M E d H):
  rim (v+u) α β k=rim v α β k+rim u α β k:=by
 simp only[rim,Pi.add_apply,poly_plus,add_mul,mul_add,sum_add_distrib]
theorem rim_smul(v:Source F M E d H)(c:F):
  rim (c•v) α β k=c•rim v α β k:=by
 simp only[rim,Pi.smul_apply,poly_times,smul_mul_assoc,mul_smul_comm,Finset.smul_sum]
theorem rim_small(v:Source F M E d H)
  (ha:narrow α w)(hb:narrow β w):narrow (rim v α β k) (H+(M-k)*w):=by
 rw[rim]
 let δ:=(Size.deg F).lift
 apply δ.sum_ok
 intro i _
 by_cases hi:M-i.val<k
 · simp only[Nat.choose_eq_zero_of_lt hi,Nat.cast_zero,zero_mul]
   exact δ.zero _
 have hh:narrow (poly (v i)) H:=poly_narrow (Nat.succ_pos _) _
 have hk:=δ.mul (δ.mul (δ.cast_ok ((M-i.val).choose k))
  (δ.mul hh (hb.pow i.val))) (ha.pow (M-i.val-k))
 have he:0+(H+i.val*w)+(M-i.val-k)*w=H+(M-k)*w:=by
  rw[zero_add,add_assoc,←add_mul,show i.val+(M-i.val-k)=M-k by omega]
 rw[he] at hk
 exact hk
theorem mix_mark(v:Source F M E d H)(k:ℕ):
  α^k*rim v α β k= ∑j∈range (k+1),
   ((-1:Bi)^j*((M-j).choose (k-j):Bi))*(β^j*mark v α β j):=by
 simp only[rim,mark_sum,Finset.mul_sum]
 rw[Finset.sum_comm (s:=range (k+1))]
 apply Finset.sum_congr rfl
 intro i _
 trans ((M-i.val).choose k:Bi)*(poly (v i)*β^i.val*α^(M-i.val))
 · by_cases hi:M-i.val<k
   · simp only[Nat.choose_eq_zero_of_lt hi,Nat.cast_zero,zero_mul,mul_zero]
   conv=>rhs;arg 2;arg 2;rw[show M-i.val=k+(M-i.val-k) by omega,pow_add]
   ring
 rw[flip_choose (show i.val≤M by omega),Finset.sum_mul]
 apply Finset.sum_congr rfl
 intro j _
 by_cases hi:i.val<j
 · simp only[Nat.choose_eq_zero_of_lt hi,Nat.cast_zero,mul_zero,zero_mul]
 have he:β^i.val=β^j*β^(i.val-j):=by
  rw[←pow_add,Nat.add_sub_of_le (not_lt.mp hi)]
 rw[he]
 ring
theorem mix_zero{R:Type*} [CommRing R](φ:Bi →+* R)
  (h:∀j<k,φ (mark v α β j)=0):
  φ α^k*φ (rim v α β k)=(-1:R)^k*(φ β^k*φ (mark v α β k)):=by
 have he:=congrArg φ (mix_mark (α:=α) (β:=β) v k)
 rw[map_mul,map_pow,sum_range_succ,map_add,map_sum,Finset.sum_eq_zero (fun j hj=>by
  rw[map_mul,map_mul,map_mul,h _ (mem_range.mp hj),mul_zero,mul_zero]),zero_add,
  Nat.sub_self,Nat.choose_zero_right,Nat.cast_one,mul_one,map_mul,map_mul,map_pow,map_pow,
  map_neg,map_one] at he
 exact he
end Koala73.Polar
end
end
end GroupLegacyPart202
section GroupLegacyPart203
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
open Koala73.Square
variable{F:Type*} [Field F]{m n E M b s d H k w:ℕ}
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable{w' A a p e:ℕ}{S t:Finset F}{U:F[X]}{g:F→F[X]}
variable{D:F[X]}{α β:Polynomial (Polynomial F)}{v:Source F M E d H}
theorem gate_drop{R:Type*} [CommRing R]{A B v r U P:R[X]}
  (hb:B=U*P)(hu:IsUnit U)(hp:P.Monic)(hd:P.natDegree=w)
  (ha:IsCoprime P A)(hc:∀j,k*w≤j→v.coeff j=0)
  (h:A^k*v=(-1:R[X])^k*(B^k*r)):r=0:=by
 rw[hb,mul_pow,mul_assoc (U^k)] at h
 have hi:P^k∣v:=by
  apply(show IsCoprime (P^k) (A^k) from ha.pow).dvd_of_dvd_mul_left
  rw[h]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _
 have he:v=0:=by
  by_contra hn
  obtain⟨q,hq⟩:=hi
  have hnq:q≠0:=by rintro rfl;simp[hq] at hn
  apply leadingCoeff_ne_zero.mpr hn
  rw[←coeff_natDegree]
  apply hc
  rw[hq,(hp.pow _).natDegree_mul' hnq,hp.natDegree_pow,hd]
  omega
 rw[he,mul_zero] at h
 have hh:P^k*r=0:=
  (hu.pow _).mul_right_eq_zero.mp (((isUnit_one.neg).pow _).mul_right_eq_zero.mp h.symm)
 by_contra hr
 exact(hp.pow _).mul_left_ne_zero hr (by rw[mul_comm];exact hh)
theorem gate_zero{R:Type*} [CommRing R](φ:Bi →+* R[X]){U P:R[X]}
  (hb:φ β=U*P)(hu:IsUnit U)(hp:P.Monic)(hd:P.natDegree=w)
  (ha:IsCoprime P (φ α))
  (hc:∀j,k*w≤j→(φ (rim v α β k)).coeff j=0)
  (h:∀j<k,φ (mark v α β j)=0):φ (mark v α β k)=0:=
 gate_drop hb hu hp hd ha hc (mix_zero φ h)
end Koala73.Polar
end
end
end GroupLegacyPart203
section GroupLegacyPart204
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
open Koala73.Square
variable{F:Type*} [Field F]{m n E M b s d H k w:ℕ}
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable{D:F[X]}{α β:Polynomial (Polynomial F)}
theorem contact{A:Type*} [CommRing A]{D y x:A}{P:A[X]}
  (hd:D∣y-x)
  (hv:∀i<s,D^(s-i)∣(taylor x P).coeff i):
  D^s∣P.eval y:=by
 have he:P.eval y=(taylor x P).eval (y-x):=by
  rw[taylor_eval,sub_add_cancel]
 rw[he,eval_eq_sum,Polynomial.sum]
 apply Finset.dvd_sum
 intro i _
 by_cases hi:i<s
 · have h:=mul_dvd_mul (hv i hi) (pow_dvd_pow_of_dvd hd i)
   rwa[←pow_add,Nat.sub_add_cancel hi.le] at h
 exact dvd_mul_of_dvd_right ((pow_dvd_pow D (le_of_not_gt hi)).trans
  (pow_dvd_pow_of_dvd hd i)) _
variable{v:Source F M E d H}{L f:F[X]}{z:F}
theorem block_contact(hn:D≠0)(ha:narrow α w)(hb:narrow β w)
  (h:block M E d H s w D α β v=0)
  (hl:L∣D)
  (hc:IsCoprime L (α.map (evalRingHom z)))
  (ht:L∣α.map (evalRingHom z)*f-β.map (evalRingHom z)):
  L^s∣(specialize (relation v) z).eval f:=by
 apply(show IsCoprime (L^s) (α.map (evalRingHom z)^M) from hc.pow).dvd_of_dvd_mul_left
 rw[←bend_eval]
 apply contact ht
 intro i hi
 have hv:=read_block hn ha hb h hi
 have hu:=_root_.map_dvd (mapRingHom (evalRingHom z)) hv
 rw[coe_mapRingHom,fixed_desc,mark] at hu
 rw[specialize,←coe_mapRingHom,←map_taylor,coeff_map]
 exact(pow_dvd_pow_of_dvd hl _).trans hu
def slots(S:Finset F)(U:F[X])(M E d H m:ℕ):=
 block M E d H m 0 (nodes S) 1 (U.map C)
theorem all_hits{S T:Finset F}{U:F[X]}(hs:T⊆S)
  (hu:∀x∈T,f.eval x=U.eval x)
  (hv:slots S U M E d H m v=0)(z:F):
  (nodes T)^m∣(specialize (relation v) z).eval f:=by
 have hl:nodes T∣nodes S:=prod_dvd_prod_of_subset _ _ _ hs
 have ha:narrow (1:Bi) 0:=(Size.deg F).lift.one
 refine block_contact (nodes_ne S) ha (constant_height U) hv hl ?_ ?_
 · rw[Polynomial.map_one]
   exact isCoprime_one_right
 rw[Polynomial.map_one,one_mul,fixed_desc]
 exact vanishes (fun x hx=>by rw[eval_sub,hu x hx,sub_self])
end Koala73.Polar
end
end
end GroupLegacyPart204
section GroupLegacyPart205
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit false
section
set_option maxHeartbeats 320000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
open Koala73.Square
variable{F:Type*} [Field F]{m n E M b s d H k w:ℕ}
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable{w' A a p e:ℕ}{S t:Finset F}{U:F[X]}{g:F→F[X]}
structure Post(F:Type*) [Field F] where
 D:F[X]
 α:Polynomial (Polynomial F)
 β:Polynomial (Polynomial F)
structure Works(P:Post F) (w:ℕ) (S t:Finset F) (g:F→F[X]):Prop where
 nonzero:P.D≠0
 free:IsCoprime P.D (nodes S)
 first:narrow P.α w
 second:narrow P.β w
 clean:∀z∈t,IsCoprime P.D (P.α.map (evalRingHom z))
 residue:∀z∈t,P.D∣P.α.map (evalRingHom z)*g z-P.β.map (evalRingHom z)
variable{P Q:Post F}
end Koala73.Polar
end
end
section
set_option maxHeartbeats 650000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
def fieldSize73:=(2130706433:ℕ)^6
end Koala73.Polar
end
end
end
end GroupLegacyPart205
section GroupLegacyPart206
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
open Koala73.Square
variable{F:Type*} [Field F]{m n E M b s d H k w:ℕ}
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable{w' A a p e:ℕ}{S t:Finset F}{U:F[X]}{g:F→F[X]}
def wire(k:ℕ)(A B:F[X]):Bi:=
 A.map C+C ((Polynomial.X:F[X])^k)*B.map C
theorem wire_at(A B:F[X])(z:F):
  (wire k A B).map (evalRingHom z)=A+C (z^k)*B:=by
 rw[wire,Polynomial.map_add,Polynomial.map_mul,fixed_desc,fixed_desc,map_C,
  coe_evalRingHom,eval_pow,eval_X]
theorem wire_size(A B:F[X]):narrow (wire k A B) k:=by
 have hA:narrow (A.map C) 0:=constant_height _
 have hB:narrow (B.map C) 0:=constant_height _
 have hp:=narrow.const (H:=k) ((Polynomial.X:F[X])^k) (natDegree_X_pow k).le
 exact(hA.mono (Nat.zero_le _)).add (hp.mul hB)
theorem outside{D:F[X]}(h:∀x∈S,D.eval x≠0):IsCoprime D (nodes S):=by
 apply IsCoprime.prod_right
 intro x hx
 exact((irreducible_X_sub_C x).coprime_iff_not_dvd.mpr
  (fun hd=>h x hx (dvd_iff_isRoot.mp hd))).symm
def post(k:ℕ)(D V A B:F[X])(w:F):Post F:=
 ⟨D,wire k A B,wire k (C w*V) (-V)⟩
theorem post_works{D V A B:F[X]}{w:F}{W:F→F[X]}
  (hn:D≠0)(hs:∀x∈S,D.eval x≠0)
  (he:∀z,W z=A+C (z^k)*B)
  (hc:∀z∈t,IsCoprime D (W z))
  (hr:∀z∈t,D∣C (z^k-w)*V+W z*g z):
  Works (post k D V A B w) k S t g:=by
 refine⟨hn,outside hs,wire_size A B,wire_size (C w*V) (-V),?_,?_⟩
 · intro z hz
   dsimp only[post]
   rw[wire_at,←he]
   exact hc z hz
 intro z hz
 dsimp only[post]
 rw[wire_at,wire_at,←he]
 apply(hr z hz).trans
 exact dvd_of_eq (by rw[map_sub];ring)
end Koala73.Polar
end
end
end GroupLegacyPart206
section GroupLegacyPart207
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
open Koala73.Square
variable{F:Type*} [Field F]{m n E M b s d H k w:ℕ}
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable{w' A a p e:ℕ}{S t:Finset F}{U:F[X]}{g:F→F[X]}
variable{D:F[X]}{α β:Polynomial (Polynomial F)}{v:Source F M E d H}
abbrev SliceRing(D:F[X]):=F[X] ⧸ Ideal.span {D}
def trimBy(D:F[X]):Bi →+* (SliceRing D)[X]:=
 (Polynomial.mapRingHom (Ideal.Quotient.mk (Ideal.span {D}))).comp Bivariate.swap.toRingEquiv.toRingHom
theorem trimBy_at{i:ℕ}:
  (trimBy D α).coeff i=0↔D∣(Bivariate.swap α).coeff i:=by
 change ((Bivariate.swap α).map _).coeff i=0↔_
 rw[coeff_map,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
theorem trimBy_iff:
  trimBy D α=0↔D.map C∣α:=by
 constructor
 · intro h
   have hh:C D∣Bivariate.swap α:=by
    rw[C_dvd_iff_dvd_coeff]
    intro j
    apply trimBy_at.mp
    rw[h,coeff_zero]
   have hu:=_root_.map_dvd Bivariate.swap hh
   rw[Bivariate.swap_C] at hu
   exact(Bivariate.swap.symm_apply_apply α) ▸ hu
 intro h
 rw[←Bivariate.swap_C] at h
 have hd:=_root_.map_dvd Bivariate.swap.symm h
 rw[AlgEquiv.symm_apply_apply] at hd
 apply Polynomial.ext_iff.mpr
 intro j
 rw[coeff_zero,trimBy_at]
 rw[C_dvd_iff_dvd_coeff] at hd
 exact hd j
theorem trimBy_wire(h A B:F[X])(w:ℕ):
  trimBy h (wire w A B) =
   C (Ideal.Quotient.mk (Ideal.span {h}) A)+Polynomial.X^w*C (Ideal.Quotient.mk (Ideal.span {h}) B):=by
 change (Bivariate.swap (wire w A B)).map _=_
 rw[wire,←Bivariate.swap_C,←Bivariate.swap_C,map_add,map_mul,
  Bivariate.swap_C (Polynomial.X^w)]
 simp only[Polynomial.map_pow,Polynomial.map_add,Polynomial.map_mul,map_X,map_C,
  show ∀q:Bi,Bivariate.swap (Bivariate.swap q)=q from fun q=>
   Bivariate.swap.symm_apply_apply q]
theorem trimBy_unit{V:F[X]}(h:IsCoprime D V)(r:ℕ):
  IsUnit (Ideal.Quotient.mk (Ideal.span {D^r}) V):=by
 have hi:=(show IsCoprime (D^r) V from h.pow_left).map (Ideal.Quotient.mk (Ideal.span {D^r}))
 rwa[Ideal.Quotient.mk_singleton_self,isCoprime_zero_left] at hi
end Koala73.Polar
end
end
end GroupLegacyPart207
section GroupLegacyPart208
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
open Koala73.Square
variable{F:Type*} [Field F]{m n E M b s d H k w:ℕ}
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable{w' A a p e:ℕ}{S t:Finset F}{U:F[X]}{g:F→F[X]}
variable{D:F[X]}{α β:Polynomial (Polynomial F)}{v:Source F M E d H}
def Fast(D:F[X])(α β:Bi)(w:ℕ):Prop:=
 ∀r:ℕ,Nontrivial (SliceRing (D^r)) →
  ∃U P:(SliceRing (D^r))[X],trimBy (D^r) β=U*P∧IsUnit U ∧
   P.Monic∧P.natDegree=w∧IsCoprime P (trimBy (D^r) α)
theorem fast_wire{V A B:F[X]}{a:F}(hw:0<w)
  (hv:IsCoprime D V)(ha:IsCoprime D (A+C a*B)):
  Fast D (wire w A B) (wire w (C a*V) (-V)) w:=by
 intro r hn
 let φ:=Ideal.Quotient.mk (Ideal.span {D^r})
 let P:=Polynomial.X^w-C (φ (C a))
 refine⟨C (φ (-V)),P,?_,?_,monic_X_pow_sub_C _ hw.ne',natDegree_X_pow_sub_C _,?_⟩
 · rw[trimBy_wire]
   change C (φ (C a*V))+Polynomial.X^w*C (φ (-V))=_
   rw[map_mul,map_mul,map_neg,map_neg]
   dsimp[P]
   ring
 · rw[map_neg]
   exact((trimBy_unit hv r).neg).map C
 have hc:IsCoprime (C (φ (A+C a*B))) P:=
  by
   obtain⟨u,hu⟩:=isUnit_iff_exists_inv.mp ((trimBy_unit ha r).map C)
   refine⟨u,0,?_⟩
   rw[zero_mul,add_zero,mul_comm u]
   exact hu
 have hu:=hc.add_mul_left_left (C (φ B))
 rw[trimBy_wire]
 apply IsCoprime.symm
 convert hu using 1
 change C (φ A)+Polynomial.X^w*C (φ B)=_
 rw[map_add,map_mul,map_add,map_mul]
 dsimp[P]
 ring
theorem fast_drop(hf:Fast D α β w)
  (hc:∀j,k*w≤j→D^(s-k)∣(Bivariate.swap (rim v α β k)).coeff j)
  (hi:∀j<k,(D^(s-j)).map C∣mark v α β j):
  (D^(s-k)).map C∣mark v α β k:=by
 rw[←trimBy_iff]
 rcases subsingleton_or_nontrivial (SliceRing (D^(s-k))) with h|h
 · exact Subsingleton.elim _ _
 obtain⟨U,P,hb,hu,hp,hd,ha⟩:=hf (s-k) h
 apply gate_zero _ hb hu hp hd ha
 · exact fun j hj=>trimBy_at.mpr (hc j hj)
 intro j hj
 rw[trimBy_iff]
 exact(_root_.map_dvd (mapRingHom C) (pow_dvd_pow D (show s-k≤ s-j by omega))).trans
  (hi j hj)
end Koala73.Polar
end
end
end GroupLegacyPart208
section GroupLegacyPart209
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
section
open Koala73.Square
variable{F:Type*} [Field F]{m n E M b s d H k w:ℕ}
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable{w' A a p e:ℕ}{S t:Finset F}{U:F[X]}{g:F→F[X]}
variable{D:F[X]}{α β:Polynomial (Polynomial F)}{v:Source F M E d H}
abbrev Pocket(F:Type*) (M H b s w:ℕ):=
 ∀i:Fin s,Grid F (H+(M-i.val)*w+1-i.val*w) ((s-i.val)*b)
def feeFast(M H b s w:ℕ):=
 ∑i:Fin s,(H+(M-i.val)*w+1-i.val*w)*((s-i.val)*b)
theorem pocket_dim:finrank F (Pocket F M H b s w)=feeFast M H b s w:=by
 simp only[feeFast,Pocket,Grid,finrank_pi_fintype,finrank_self,
  sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
def latch(M E d H s w:ℕ)(D:F[X])(α β:Bi):
  Source F M E d H →ₗ[F] Pocket F M H D.natDegree s w where
 toFun v k j i:=
  (modByMonicHom (normalize (D^(s-k.val)))
   ((Bivariate.swap (rim v α β k.val)).coeff (j.val+k.val*w))).coeff i.val
 map_add':=by
  intro v u
  funext k j i
  rw[rim_add,map_add Bivariate.swap,coeff_add,map_add (modByMonicHom _),coeff_add]
  rfl
 map_smul':=by
  intro x v
  funext k j i
  rw[rim_smul,map_smul,AddMonoidAlgebra.coeff_smul_apply,map_smul,
    AddMonoidAlgebra.coeff_smul_apply]
  rfl
theorem read_latch(hn:D≠0)(ha:narrow α w)(hb:narrow β w)
  (hf:Fast D α β w)
  (h:latch M E d H s w D α β v=0)(hk:k<s):
  (D^(s-k)).map C∣mark v α β k:=by
 induction k using Nat.strong_induction_on with
 | ind k ih=>
  refine fast_drop hf ?_ (fun j hj=>ih j hj (hj.trans hk))
  intro j hj
  by_cases hu:j≤H+(M-k)*w
  · apply full_mod (pow_ne_zero _ hn)
    intro i hi
    rw[natDegree_pow] at hi
    have hm:j-k*w<H+(M-k)*w+1-k*w:=by omega
    have he:=congrFun (congrFun (congrFun h ⟨k,hk⟩) ⟨j-k*w,hm⟩) ⟨i,hi⟩
    change ((modByMonicHom (normalize (D^(s-k))) _).coeff i=0) at he
    simp only[Nat.sub_add_cancel hj] at he
    exact he
  have hl:=narrow_iff.mp (rim_small (k:=k) v ha hb)
  rw[coeff_eq_zero_of_natDegree_lt (hl.trans_lt (not_le.mp hu))]
  exact dvd_zero _
variable{L f:F[X]}{z:F}
theorem latch_contact(hn:D≠0)(ha:narrow α w)(hb:narrow β w)
  (hf:Fast D α β w)(h:latch M E d H s w D α β v=0)
  (hl:L∣D)
  (hc:IsCoprime L (α.map (evalRingHom z)))
  (ht:L∣α.map (evalRingHom z)*f-β.map (evalRingHom z)):
  L^s∣(specialize (relation v) z).eval f:=by
 apply(show IsCoprime (L^s) (α.map (evalRingHom z)^M) from hc.pow).dvd_of_dvd_mul_left
 rw[←bend_eval]
 apply contact ht
 intro i hi
 have hv:=read_latch hn ha hb hf h hi
 have hu:=_root_.map_dvd (mapRingHom (evalRingHom z)) hv
 rw[coe_mapRingHom,fixed_desc,mark] at hu
 rw[specialize,←coe_mapRingHom,←map_taylor,coeff_map]
 exact(pow_dvd_pow_of_dvd hl _).trans hu
end
section
theorem toll_formula(M b H s p:ℕ):
  toll M H b s p =
  (∑i:Fin s,(s-i.val))*b*(H+1)+(∑i:Fin s,(s-i.val)*(M-i.val))*b*p:=by
 rw[toll,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul,←sum_add_distrib]
 apply sum_congr rfl
 intro i _
 ring
theorem supply_floor{M c:ℕ}(hf:(∑i:Fin (M+1),i.val)=c)(E d H:ℕ):
  (M+1)*E*(H+1)≤ supply M E d H+c*d*(H+1):=by
 have he (i:ℕ):E≤E-i*d+i*d:=by omega
 have hq:(M+1)*E≤ ∑i:Fin (M+1),(E-i.val*d+i.val*d):=by
  rw[←smul_eq_mul]
  simpa only[sum_const,card_univ,Fintype.card_fin] using
   (Finset.sum_le_sum (s:=univ) (f:=fun _:Fin (M+1)=>E)
    (g:=fun i:Fin (M+1)=>E-i.val*d+i.val*d) (fun i _=>he i))
 rw[sum_add_distrib,←Finset.sum_mul,hf] at hq
 rw[supply,←Finset.sum_mul,←add_mul]
 exact Nat.mul_le_mul_right _ hq
end
end Koala73.Polar
end
end
end GroupLegacyPart209
section GroupLegacyPart210
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit false
section
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
section
open Koala73.Square
variable{F:Type*} [Field F]{m n E M b s d H k w:ℕ}
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable{w' A a p e:ℕ}{S t:Finset F}{U:F[X]}{g:F→F[X]}
variable{D:F[X]}{α β:Polynomial (Polynomial F)}{v:Source F M E d H}
def fastSpace(M E d H n m b s w a w':ℕ):=toll M H n m 0 +
 (feeFast M H b s w+feeFast M H a s w')<supply M E d H
variable{P Q:Post F}
def Post.exam(P:Post F)(M E d H s w:ℕ):=
 latch M E d H s w P.D P.α P.β
theorem kernel_fast(h:fastSpace M E d H S.card m P.D.natDegree s w Q.D.natDegree w')(U:F[X]):
  ∃v:Source F M E d H,v≠0∧slots S U M E d H m v=0 ∧
   P.exam M E d H s w v=0∧Q.exam M E d H s w' v=0:=by
 let φ:=(slots S U M E d H m).prod
  ((P.exam M E d H s w).prod (Q.exam M E d H s w'))
 have hlt:=LinearMap.ker_ne_bot_of_finrank_lt (f:=φ) (by
  rw[finrank_prod,finrank_prod,source_dim,target_dim,pocket_dim,pocket_dim,nodes_deg]
  exact h)
 obtain⟨v,hv,hne⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hlt
 refine⟨v,hne,?_⟩
 change (slots S U M E d H m v,(P.exam M E d H s w v,Q.exam M E d H s w' v))=0 at hv
 rwa[Prod.mk_eq_zero,Prod.mk_eq_zero] at hv
theorem Works.prove_fast{v:Source F M E d H}{z:F}
  (hp:Works P w S t g)(hf:Fast P.D P.α P.β w)(h:P.exam M E d H s w v=0)(hz:z∈t):
  P.D^s∣(specialize (relation v) z).eval (g z):=
 latch_contact hp.nonzero hp.first hp.second hf h dvd_rfl (hp.clean z hz) (hp.residue z hz)
theorem forces_fast{v:Source F M E d H}{z:F}{T:Finset F}
  (hp:Works P w S t g)(hq:Works Q w' S t g)(hc:IsCoprime P.D Q.D)
  (hf:Fast P.D P.α P.β w)(hfa:Fast Q.D Q.α Q.β w')
  (hz:z∈t)(hT:T⊆S)(hu:∀x∈T,(g z).eval x=U.eval x)
  (h₁:slots S U M E d H m v=0)
  (h₂:P.exam M E d H s w v=0)(h₃:Q.exam M E d H s w' v=0):
  (nodes T)^m*(P.D^s*Q.D^s)∣(specialize (relation v) z).eval (g z):=by
 have hd:nodes T∣nodes S:=prod_dvd_prod_of_subset _ _ _ hT
 have hb:IsCoprime (nodes T) P.D:=hp.free.symm.of_isCoprime_of_dvd_left hd
 have ha:IsCoprime (nodes T) Q.D:=hq.free.symm.of_isCoprime_of_dvd_left hd
 exact(hb.pow.mul_right ha.pow).mul_dvd (all_hits hT hu h₁ z)
  (hc.pow.mul_dvd (hp.prove_fast hf h₂ hz) (hq.prove_fast hfa h₃ hz))
theorem generate_fast(ht:Instance S U g t A d)(hp:Works P w S t g)
  (hq:Works Q w' S t g)(hc:IsCoprime P.D Q.D)
  (hF:Fast P.D P.α P.β w)(hG:Fast Q.D Q.α Q.β w')
  (h:fastSpace M E d H S.card m P.D.natDegree s w Q.D.natDegree w')
  (he:E≤ m*A+(s*P.D.natDegree+s*Q.D.natDegree))(he':0<E):
  ∃q:Aj,q≠0∧q.natDegree≤M∧Fit q E d ∧
   (∀i,narrow (q.coeff i) H)∧Rooted q t g:=by
 obtain⟨v,hv,h₁,h₂,h₃⟩:=kernel_fast h U
 obtain⟨hM,hf,hh⟩:=relation_small (v:=v)
 refine⟨relation v,relation_ne hv,hM,fun i hi=>
  (hf i hi).trans (Nat.sub_le _ _),hh,?_⟩
 intro z hz
 obtain⟨T,hs,hA,hu⟩:=ht.rich z hz
 have hd:=forces_fast hp hq hc hF hG hz hs hu h₁ h₂ h₃
 have hw:Fit (specialize (relation v) z) (E-1) d:=hf.mapping (evalRingHom z)
 have hj:=hw.eval_le (ht.deg z hz)
 by_contra hn
 have hk:=(natDegree_le_of_dvd hd hn).trans hj
 rw[natDegree_mul (pow_ne_zero _ (nodes_ne T))
   (mul_ne_zero (pow_ne_zero _ hp.nonzero) (pow_ne_zero _ hq.nonzero)),
  natDegree_mul (pow_ne_zero _ hp.nonzero) (pow_ne_zero _ hq.nonzero),
  natDegree_pow,nodes_deg,natDegree_pow,natDegree_pow] at hk
 have:=Nat.mul_le_mul_left m hA
 omega
structure FastProfile(p N L n b A d m s M E H e:ℕ):Prop where
 available:fastSpace M E d H n m b s 1 b p
 adequate:E≤ m*A+(s*b+s*b)
 live:0<E
 degree:M<p
 expression:M*(n+E)+M*E≤e
 char:e<p
 field:e*(2*M)<N
 sites:n+4*M*E+L*E<N
 tight:priceTag M e (A-d)*H+M*(A-d)<L*(A-d)
theorem fast_impossible[Fintype F][CharP F p][Fact p.Prime]
  (ht:Instance S U g t A d)(hp:Works P 1 S t g)
  (hq:Works Q p S t g)(hc:IsCoprime P.D Q.D)
  (hF:Fast P.D P.α P.β 1)(hG:Fast Q.D Q.α Q.β p)
  (hh:Q.D.natDegree=P.D.natDegree)
  (h:FastProfile p (Fintype.card F) t.card S.card P.D.natDegree A d m s M E H e):False:=by
 have hcap:Cap F p M S.card E e:=
  ⟨h.degree,h.expression,h.char,h.field⟩
 obtain⟨q,hn,hm,hf,hz,hr⟩:=generate_fast (m:=m) (s:=s) (M:=M) (E:=E) (H:=H) ht hp hq hc hF hG
  (by rw[hh];exact h.available) (by rw[hh];exact h.adequate) h.live
 exact h.tight.not_ge (surface_bound hcap le_rfl ht hr hn hm hf hz h.sites)
end
section
theorem fast_formula{M b H w:ℕ}(h:M*w≤H):
  feeFast M H b M w+(∑i:Fin M,(M-i.val)*i.val)*b*w=toll M H b M w:=by
 rw[feeFast,toll,Finset.sum_mul,Finset.sum_mul,←sum_add_distrib]
 apply sum_congr rfl
 intro i _
 have h₁:=(Nat.mul_le_mul_right w i.isLt.le).trans h
 have he:i.val*w*((M-i.val)*b)=(M-i.val)*i.val*b*w:=by ring
 rw[←he,←add_mul,Nat.sub_add_cancel (by omega)]
theorem fast_exact{M b H w c r t:ℕ}(h:M*w≤H)
  (hc:(∑i:Fin M,(M-i.val))=c)
  (hr:(∑i:Fin M,(M-i.val)*(M-i.val))=r+t)
  (ht:(∑i:Fin M,(M-i.val)*i.val)=t):
  feeFast M H b M w=c*b*(H+1)+r*b*w:=by
 have he:=fast_formula (b:=b) h
 rw[ht,toll_formula,hc,hr,add_mul,add_mul,←add_assoc] at he
 exact add_right_cancel he
end
end Koala73.Polar
end
end
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
namespace Pocket19
def fieldSize73:=(2130706433:ℕ)^6
def listSize73:=132973481616967378
def limitX(b:ℕ):=13*176547+38*b
def limitR(b:ℕ):=19*(262144+limitX b)+19*limitX b
theorem toll_c(n H:ℕ):toll 19 H n 13 0=91*n*(H+1):=by
 rw[toll_formula,mul_zero,add_zero,show(∑i:Fin 13,(13-i.val))=91 by decide+kernel]
theorem toll_p(b H p:ℕ)(h:19*p≤H):feeFast 19 H b 19 p=190*b*(H+1)+1330*b*p:=by
 exact fast_exact (t:=1140) h Kq Kq Kq
theorem supply_lower(E d H:ℕ):
  20*E*(H+1)≤ supply 19 E d H+190*d*(H+1):=
 supply_floor (M:=19) Kq E d H
theorem room_enough(b a H:ℕ)
  (hh:19*2130706433≤H)
  (hc:91*262144*(H+1)+(190*b*(H+1)+1330*b*1+
    (190*b*(H+1)+1330*b*2130706433))+190*(131071+b-a)*(H+1)<20*limitX b*(H+1)):
  fastSpace 19 (limitX b) (131071+b-a) H 262144 13 b 19 1 b 2130706433:=by
 rw[fastSpace,toll_c,toll_p b H 1 (by omega),toll_p b H _ hh]
 exact Nat.add_lt_add_iff_right.mp (hc.trans_le (supply_lower ..))
def Covers(b a H:ℕ):=
  FastProfile 2130706433 fieldSize73 listSize73 262144 b 176547
   (131071+b-a) 13 19 19 (limitX b) H (limitR b)
theorem range_checks{b a:ℕ}(hl:15542≤b+a)(hu:b≤21100)(ha:a≤b+3464):
  ∃H,Covers b a H:=by
 by_cases h15581:b≤15581
 · refine⟨455908891769,room_enough _ _ _ Dp ?_,?_,?_,by decide,le_rfl,?_,?_,?_,?_⟩ <;>
    simp only[fieldSize73,listSize73,limitX,limitR,priceTag]<;>omega
 by_cases h17144:b≤17144
 · refine⟨423746118079,room_enough _ _ _ Dp ?_,?_,?_,by decide,le_rfl,?_,?_,?_,?_⟩ <;>
    simp only[fieldSize73,listSize73,limitX,limitR,priceTag]<;>omega
 refine⟨121109386425,room_enough _ _ _ Dp ?_,?_,?_,by decide,le_rfl,?_,?_,?_,?_⟩ <;>
  simp only[fieldSize73,listSize73,limitX,limitR,priceTag]<;>omega
end Pocket19
end Koala73.Polar
end
end
section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable{u:Words}{f g:Decoders}{s t:Finset K}{a b n:ℕ}
open Twin
variable{P Q R:Form3}{z:K}{i:I}
variable{E:Type} [CommRing E]
variable{w y c:K}{B V:Polynomial K}{r:I→K}{F:Decoders}
namespace Chord
variable(h:Chord r g t B V F a w)
open Koala73.Polar
section
def arena:=Finset.univ.image (P1.node:I→K)
theorem size_arena:arena.card=262144:=by
 rw[arena,card_image_of_injective _ P1.node.injective,card_univ]
 exact IRSProfile.card_index
theorem clear_arena(hi:NoSites B):∀x∈arena,B.eval x≠0:=by
 intro x hx
 obtain⟨j,_,rfl⟩:=mem_image.mp hx
 exact hi j
def primary(B V:Polynomial K)(F:Decoders)(w:K):=
 post 1 B V (F 0) (F 1-F 0) w
def secondary(B V:Polynomial K)(F:Decoders)(w:K):=
 post p (turn B) (turn V) (turn (F 0)) (turn (F 1-F 0)) (σ w)
theorem turnC(x:K):turn (Polynomial.C x)=Polynomial.C (σ x):=
 Polynomial.map_C σ
include h
theorem packets(hs:s⊆t):∃u:Polynomial K,
  Instance arena u g s 176547 (131071+B.natDegree):=by
 let u:=Lagrange.interpolate univ (P1.node:I→K) r
 refine⟨u,h.inj.mono hs,fun z hz=>(h.degree z (hs hz)).trans (Nat.sub_le _ _),?_⟩
 intro z hz
 let T:=marks r (g z)
 refine⟨T.image (P1.node:I→K),image_mono _ (subset_univ T),?_,?_⟩
 · rw[card_image_of_injective _ P1.node.injective]
   exact h.mass z (hs hz)
 intro x hx
 obtain⟨j,hj,rfl⟩:=mem_image.mp hx
 exact(mem_filter.mp hj).2.trans
  (Lagrange.eval_interpolate_at_node r P1.node.injective.injOn (mem_univ _)).symm
theorem primary_works(hs:s⊆t):Works (primary B V F w) 1 arena s g:=by
 apply post_works (W:=F) h.nonzero (clear_arena h.sites)
 · intro z
   rw[pow_one]
   exact h.affine z
 · exact fun z hz=>h.clean z (hs hz)
 intro z hz
 rw[pow_one]
 exact h.residue z (hs hz)
theorem secondary_works(hs:s⊆t):Works (secondary B V F w) p arena s g:=by
 have hn:turn B≠0:=(Polynomial.map_ne_zero_iff σ.injective).mpr h.nonzero
 have hi:NoSites (turn B):=by
  intro j
  rw[eval_turn]
  exact(map_ne_zero_iff _ σ.injective).mpr (h.sites j)
 apply post_works (W:=fun z=>turn (F z)) hn (clear_arena hi)
 · intro z
   rw[h.affine z,map_add,map_mul,turnC]
   rfl
 · exact fun z hz=>(h.clean z (hs hz)).map turn
 intro z hz
 have hu:=map_dvd turn (h.residue z (hs hz))
 rw[map_add,map_mul,map_mul,turnC,map_sub,h.fixed z (hs hz)] at hu
 exact hu
end
section
include h
theorem sharp_packets(hs:s⊆t):∃u:Polynomial K,
  Instance arena u g s 176547 (131071+B.natDegree-a):=by
 obtain⟨u,hu⟩:=h.packets hs
 exact⟨u,hu.diff,fun z hz=>h.degree z (hs hz),hu.rich⟩
theorem primary_fast:Fast B (primary B V F w).α (primary B V F w).β 1:=by
 apply fast_wire Nat.one_pos h.slope
 rw[←h.affine w]
 exact h.clean w h.anchor
theorem secondary_fast:Fast (turn B) (secondary B V F w).α (secondary B V F w).β p:=by
 apply fast_wire (show 0<p by decide) (h.slope.map turn)
 have hu:=(h.clean w h.anchor).map turn
 rw[h.affine w,map_add,map_mul,turnC] at hu
 exact hu
theorem pocket_limit:B.natDegree+a≤15541:=by
 by_contra! hb
 obtain⟨H,hc⟩:=Pocket19.range_checks hb h.cap h.price
 obtain⟨u,hu,he⟩:=Finset.exists_subset_card_eq h.large
 obtain⟨U,ht⟩:=h.sharp_packets hu
 have hv:Fintype.card K=fieldSize73:=Sol1.C64.native_field_card
 have hm:(secondary B V F w).D.natDegree=(primary B V F w).D.natDegree:=
  turn_degree _
 have hq:FastProfile p (Fintype.card K) u.card arena.card
   (primary B V F w).D.natDegree 176547 (131071+B.natDegree-a) 13 19 19
   (Pocket19.limitX B.natDegree) H (Pocket19.limitR B.natDegree):=by
  rw[size_arena,hv,he]
  exact hc
 exact fast_impossible ht (h.primary_works hu) (h.secondary_works hu) h.sep h.primary_fast h.secondary_fast hm hq
end
end Chord
end Koala73.Slices.Orbit
end
end
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Sail
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable{r:I→K}{g:Decoders}{t:Finset K}{a d m n:ℕ}{z:K}
abbrev J:=Fin 3
abbrev Space(E:Type) [CommRing E]:=MvPolynomial J E
abbrev Series:=Space (Polynomial K)
abbrev Forms:=Space Generic
abbrev gen:=MvPolynomial.map (σ:=J) toGeneric
def jet(g:Decoders)(z:K)(j:J):=Polynomial.hasseDeriv j.val (g z)
def atJet(g:Decoders)(z:K):=toGeneric ∘ jet g z
theorem jet0(g:Decoders)(z:K):jet g z 0=g z:=by
 change Polynomial.hasseDeriv 0 _=_
 simp
theorem to_curve(g:Decoders)(z:K)(p:Series):
  eval (atJet g z) (gen p)=toGeneric (eval (jet g z) p):=by
 rw[atJet,gen,eval_map,eval₂_comp]
def wt:J→ℕ:= ![77,242,484]
def group(j:J):Fin 2:=if j=0 then 0 else 1
def cost(k:Fin 2):J→ℕ:=fun j=>wt j*colour group k j
def Bound{E:Type} [CommRing E](n:ℕ)(p:Space E):Prop:=
 ∀k:Fin 2,WeightCap (cost k) n p
end Koala73.Slices.Orbit.Sail
end
end
section
set_option maxHeartbeats 350000
set_option maxRecDepth 2800
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Koala73.Slices.Orbit.Sail
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable{r:I→K}{g:Decoders}{t:Finset K}{a d m n:ℕ}{z:K}
attribute [local irreducible] source
theorem injective (h : Packet r g t a) : Set.InjOn (atJet g) (t : Set K) := by
  intro x hx y hy he
  have hv : toGeneric (jet g x 0) = toGeneric (jet g y 0) := congrFun he 0
  rw [jet0,jet0] at hv
  exact h.inj hx hy (injGeneric hv)
theorem wpos(i:J):0<wt i:=by fin_cases i<;>decide
theorem wsz(i:J):wt i≤484:=by fin_cases i<;>decide
theorem wchar(i:J):(wt i:Generic)≠0:=by
 have hk:(wt i:K)≠0:=fun hz=>Nat.not_dvd_of_pos_of_lt (wpos i)
  ((wsz i).trans_lt (by decide:484<2130706433))
  ((CharP.cast_eq_zero_iff K 2130706433 _).mp hz)
 simpa using (map_ne_zero_iff (toGeneric.comp Polynomial.C)
  (toGeneric.comp Polynomial.C).injective).mpr hk
end Koala73.Slices.Orbit.Sail
end
end
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Sail
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable{r:I→K}{g:Decoders}{t:Finset K}{a d m n:ℕ}{z:K}
section
abbrev At:=J→Generic
abbrev Seg:=Blocks group
abbrev ProductRing:=MvPolynomial Seg Generic
abbrev budget:ℕ:=247900*18634
def rateD(j:ℕ):=if j=3 then 18636 else budget
theorem min_rate(j:ℕ):18636≤rateD j:=by
 rw[rateD];split<;>decide
theorem axis_size:Nat.card J=3:=by simp[J]
theorem bill:GraphBill group 3:=by
 intro n
 let b:Fin 2→ℕ:=fun i=>if i=0 then 1 else 2
 have he:(∏i,(n+Fintype.card (Block group i)).choose (Fintype.card (Block group i))) =
   ∏i,(n+b i).choose (b i):=by
  apply prod_congr rfl
  intro i _
  have h:Fintype.card (Block group i)=b i:=by fin_cases i<;>decide+kernel
  rw[h]
 rw[axis_size]
 refine le_trans (le_of_eq ?_) (show(∏i,(n+b i).choose (b i))≤_ from ?_)
 · convert he using 1
   simp only[←Nat.card_eq_fintype_card]
 rw[Fin.prod_univ_succ,Fin.prod_univ_succ]
 norm_num[b]
 have ht:=Nat.add_one_mul_choose_eq (n+2) 2
 rw[show n+3=n+2+1 by omega,mul_comm 3]
 exact(Nat.mul_le_mul_right _ (show n+1≤n+2+1 by omega)).trans_eq ht
theorem lift_cost{p:Forms}(h:Bound n p)(c:At):
  ∃Q:ProductRing,Q.totalDegree≤n∧seg group Q=pull wt c p:=by
 exact seg_lift (b:=group) (fun i=>WeightCap.power (h i) c)
structure Grid(g:Decoders) (t:Finset K) (L:ℕ) where
 c:At
 T:Finset At
 P:Ideal ProductRing
 dense:Concentrated L (T.image (segPoint group)) P
 projected:∀x∈T, ∃z∈t,project wt c x=atJet g z
theorem price(h:Packet r g t a):
  allowance rateD (Nat.card J)*3<t.card * ∏i,wt i:=by
 rw[axis_size]
 refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right _ h.large)
 rw[show(∏i:J,wt i)=77*242*484 by norm_num[wt,Fin.prod_univ_succ,J]]
 decide+kernel
end
section
theorem Grid.lower_dimension(V:Grid g t (18636)){p:Forms}
  (hne:p≠0)(hp:Bound 18634 p)(hz:∀z∈t,eval (atJet g z) p=0):
  dim V.P≤2:=by
 obtain⟨Q,hQ,heq⟩:=lift_cost hp V.c
 have hc:1<((18636:ℕ):ℚ):=by exact_mod_cast (show 1<18636 by omega)
 have hd:(Fintype.card (Fin 2):ℚ)<((18636:ℕ):ℚ):=by
  rw[Fintype.card_fin];exact_mod_cast (show 2<18636 by omega)
 have hm:Q∈V.P:=by
  refine V.dense.impose (by linarith) (by decide:0<1) ?_ ?_
  · intro x hx
    obtain⟨y,hy,rfl⟩:=mem_image.mp (mem_filter.mp hx).1
    obtain⟨z,hz',hproj⟩:=V.projected y hy
    rw[thick_one,aeval_eq_eval,seg_eval,heq,eval_pull,hproj,hz z hz']
  · rw[Nat.cast_one,mul_one]
    exact_mod_cast (hQ.trans_lt (show 18634<18636 by omega))
 have hP:(graph group Generic).IsPrime:=RingHom.ker_isPrime _
 have hn:Q∉graph group Generic:=by
  rw[graph,RingHom.mem_ker,heq]
  exact(map_ne_zero_iff _ (pull_injective _ wpos _)).mpr hne
 have hu:=(principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
  hP (f:=Q) hn le_rfl).1
 have hr:dim V.P≤dim (graph group Generic⊔Ideal.span {Q}):=
  natDegree_affineHilbertPolynomial_le_of_le
   (sup_le (V.dense.graph_le hc hd) ((Ideal.span_singleton_le_iff_mem _).mpr hm))
 exact(hr.trans hu).trans_eq (congrArg (· - 1) ((graph_dim _).trans axis_size))
abbrev Cloud(g:Decoders) (t:Finset K):=Grid g t budget
theorem choose(h:Packet r g t a){p:Forms}
  (hne:p≠0)(hp:Bound 18634 p)(hz:∀z∈t,eval (atJet g z) p=0):
  Nonempty (Cloud g t):=by
 have hcard:=price h
 rw[←Finset.card_image_of_injOn (injective h)] at hcard
 obtain⟨c,T,hT,hproj⟩:=full_fibres wpos wchar (t.image (atJet g))
 rw[←hT] at hcard
 let R':=rateD
 let y:ℕ→ℚ:=fun i=>(allowance R' i:ℚ)
 have hpos (i:ℕ):0<y i:=by
  unfold y
  exact_mod_cast (allowance_pos R' (fun j=>lt_of_lt_of_le Dp (min_rate j)) i)
 obtain⟨P,hcl,hu⟩:=bill.choose (T:=T) (p:=y) (by simp[y,allowance]) hpos
  (by unfold y;exact_mod_cast hcard)
 have hv:Concentrated (R' (dim P)) (T.image (segPoint group)) P:=by
  refine⟨y,hpos,?_,hcl⟩
  change (allowance R' (dim P-1):ℚ)*R' (dim P)≤allowance R' (dim P)
  suffices hh:allowance R' (dim P-1)*R' (dim P)=allowance R' (dim P) by
   exact_mod_cast hh.le
  conv=>rhs;rw[←Nat.sub_add_cancel hcl.positive,allowance,Nat.sub_add_cancel hcl.positive]
 have hm:∀x∈T, ∃z∈t,project wt c x=atJet g z:=by
  intro x hx
  obtain⟨z,hz,hv⟩:=mem_image.mp (hproj x hx)
  exact⟨z,hz,hv.symm⟩
 by_cases hd:dim P=3
 · have hr:R' (dim P)=18636:=by simp[R',rateD,hd]
   rw[hr] at hv
   let V:Grid g t (18636):=⟨c,T,P,hv,hm⟩
   have hh:dim P≤2:=V.lower_dimension hne hp hz
   omega
 · have hr:R' (dim P)=budget:=by simp[R',rateD,hd]
   rw[hr] at hv
   exact⟨⟨c,T,P,hv,hm⟩⟩
theorem Bound.mapped{p:Series}(hp:Bound n p)(φ:Polynomial K →+* Generic):
  Bound n (MvPolynomial.map φ p):=fun k=>(hp k).mapped _
theorem sample(h:Packet r g t a){p:Series}(hn:p≠0)(hc:Bound 18634 p)
  (hv:∀z∈t,eval (jet g z) p=0):Nonempty (Cloud g t):=by
 refine choose h ((map_ne_zero_iff _ (MvPolynomial.map_injective _ injGeneric)).mpr hn)
  (hc.mapped toGeneric) (fun z hz=> ?_)
 rw[to_curve,hv z hz,map_zero]
end
section
namespace Grid
variable(V:Cloud g t)
abbrev population:=V.T.image (segPoint group)
abbrev sample:=sites V.population V.P
def labels:Finset K:=t.filter fun z=>
 ∃x,segPoint group x∈V.sample∧project wt V.c x=atJet g z
theorem sub:V.labels⊆t:=filter_subset _ _
theorem labelled(y:Seg→Generic)(hy:y∈V.sample):
  ∃z∈V.labels, ∃x,y=segPoint group x∧project wt V.c x=atJet g z:=by
 obtain⟨x,hx,rfl⟩:=mem_image.mp (mem_filter.mp hy).1
 obtain⟨z,hz,hp⟩:=V.projected x hx
 exact⟨z,mem_filter.mpr ⟨hz,x,hy,hp⟩,x,rfl,hp⟩
set_option linter.unusedSectionVars false in
include V in
theorem large:(Fintype.card (Fin 2):ℚ)<budget:=by
 rw[Fintype.card_fin]
 exact_mod_cast (show 2<budget by decide)
set_option linter.unusedSectionVars false in
include V in
theorem one_lt:1<(budget:ℚ):=by
 exact_mod_cast (show 1<budget by decide)
set_option linter.unusedSectionVars false in
include V in
theorem pay_pos:0<(budget:ℚ):=by linarith [V.one_lt]
def floor:Ideal (Forms):=V.P.comap (lineLift group)
def locus:Ideal (Forms):=downstairs wt V.c V.floor
theorem prime:V.locus.IsPrime:=prime_down (V.dense.prime.comap _)
variable{p:Forms}
theorem on{z:K}(hp:p∈V.locus)(hz:z∈V.labels):
  eval (atJet g z) p=0:=by
 obtain⟨x,hx,he⟩:=(mem_filter.mp hz).2
 have hv:=(mem_filter.mp hx).2 _ (show lineLift group (pull wt V.c p)∈V.P from hp)
 rwa[aeval_eq_eval,seg_back,eval_pull,he] at hv
theorem identity(h:Bound n p)(he:n<budget)(hv:∀z∈V.labels,eval (atJet g z) p=0):p∈V.locus:=by
 obtain⟨Q,hQ,hq⟩:=lift_cost h V.c
 have hm:Q∈V.P:=by
  refine V.dense.impose V.pay_pos (by decide:0<1) ?_ ?_
  · intro y hy
    obtain⟨z,hz,x,rfl,hx⟩:=V.labelled y hy
    rw[thick_one,aeval_eq_eval,seg_eval,hq,eval_pull,hx,hv z hz]
  · rw[Nat.cast_one,mul_one];exact_mod_cast hQ.trans_lt he
 have hm':=V.dense.graph_mod V.one_lt V.large Q
 rw[hq] at hm'
 change lineLift group (pull wt V.c p)∈V.P
 simpa only[sub_sub_cancel] using V.P.sub_mem hm hm'
end Grid
end
section
variable{V:Cloud g t}{i:J}{p:Series}
structure Regular(V:Cloud g t) (i:J) (p:Series):Prop where
 zero:gen p∈V.locus
 cap:Bound 18634 p
 last:∀j∈p.vars,j.val≤ i.val
 diff:gen (pderiv i p)∉V.locus
theorem low_total{q:Forms}(hp:Bound 18634 q):q.totalDegree≤37268:=by
 apply Finset.sup_le
 intro e he
 have h₀:=hp 0 e he
 have h₁:=hp 1 e he
 change Finsupp.degree e≤37268
 rw[Finsupp.degree_eq_weight_one]
 refine le_trans ?_ (Nat.add_le_add h₀ h₁)
 rw[Finsupp.weight_eq_sum,Finsupp.weight_eq_sum,Finsupp.weight_eq_sum,←sum_add_distrib]
 apply sum_le_sum
 intro j _
 simp only[smul_eq_mul,←mul_add]
 apply Nat.mul_le_mul_left
 have hh:=wpos j
 unfold cost colour
 rcases show group j=0∨group j=1 from by omega with h | h<;>simp[h]<;>omega
theorem reduce(V:Cloud g t)(hn:gen p≠0)(hv:gen p∈V.locus)
  (hp:Bound 18634 p)(m:ℕ)(hm:(gen p).totalDegree≤ m):
  ∃i q,Regular V i q:=by
 induction m using Nat.strong_induction_on generalizing p with
 | ind m ih=>
  have hu:(gen p).vars.Nonempty:=by
   by_contra hx
   have he:=vars_eq_empty_iff_eq_C.mp (Finset.not_nonempty_iff_eq_empty.mp hx)
   have hc:(gen p).coeff 0≠0:=fun hz=>hn (by rw[he,hz,map_zero])
   have hunit:IsUnit (gen p):=he.symm ▸ (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C
   exact V.prime.ne_top (Ideal.eq_top_of_isUnit_mem V.locus hv hunit)
  let i:=(gen p).vars.max' hu
  have hi:i∈(gen p).vars:=max'_mem _ _
  let q:=pderiv i p
  by_cases hq:gen q∈V.locus
  · have hd:(gen p).totalDegree<2130706433:=(low_total (hp.mapped toGeneric)).trans_lt (by decide:37268<2130706433)
    have he:gen q=pderiv i (gen p):=by rw[gen,←pderiv_map]
    have ha:=active_partial hd hi
    have hb:=partial_degree _ ha
    exact ih (gen q).totalDegree (by rw[he];omega) (by rwa[he]) hq
     (fun k=>((hp k).pd _).mono (Nat.sub_le ..)) le_rfl
  refine⟨i,p,hv,hp,fun j hj=> ?_,hq⟩
  have hh:j∈(gen p).vars:=by rwa[gen,vars_map_of_injective _ injGeneric]
  exact show j≤ i from le_max' _ _ hh
end
end Koala73.Slices.Orbit.Sail
end
end
end
end GroupLegacyPart210
section GroupLegacyPart211
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Sail
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable{r:I→K}{g:Decoders}{t:Finset K}{a d m n:ℕ}{z:K}
variable{V:Cloud g t}{i:J}{p:Series}
def curve(i:J)(g:Decoders)(z:K)(j:J):=if j.val≤ i.val then jet g z j else 0
def stride(i j:J):Series:=
 if h:j.val< i.val then
  C ((j.val+1:ℕ):Polynomial K)*MvPolynomial.X (⟨j.val+1,by unfold J at *;omega⟩:J)
 else 0
theorem stride_zero(i:J):stride i i=0:=by simp[stride]
theorem stride_eval(i:J)(g:Decoders)(z:K)(j:J)(ht:j≠i):
  eval (curve i g z) (stride i j)=Polynomial.derivative (curve i g z j):=by
 by_cases he:j.val< i.val
 · simp only[stride,he,dite_true,map_mul,eval_C,eval_X,curve,jet,
    show j.val+1≤ i.val by omega,he.le,ite_true]
   have hg:=DFunLike.congr_fun (Polynomial.hasseDeriv_comp 1 j.val) (g z)
   rw[Polynomial.hasseDeriv_one,add_comm 1,Nat.choose_one_right] at hg
   rw[LinearMap.comp_apply,LinearMap.smul_apply,nsmul_eq_mul] at hg
   exact hg.symm
 have hh:¬ j.val≤ i.val:=fun hu=>ht (Fin.ext (Nat.le_antisymm hu (by omega)))
 simp[stride,he,curve,hh]
theorem curve_eq{q:Series}(h:∀j∈q.vars,j.val≤ i.val)
  (g:Decoders)(z:K):eval (curve i g z) q=eval (jet g z) q:=by
 refine hom_congr_vars ?_ ?_ rfl
 · apply RingHom.ext;intro r;simp
 intro j hj _
 simp[curve,h j hj]
theorem curve_zero(h:Regular V i p)(hz:z∈V.labels):eval (curve i g z) p=0:=by
 rw[curve_eq h.last]
 have hv:=V.on h.zero hz
 rw[to_curve] at hv
 exact(map_eq_zero_iff _ injGeneric).mp hv
theorem stride_cost(k:Fin 2)(i j:J):WeightCap (cost k) (cost k j+cost k i) (stride i j):=by
 rw[stride]
 split
 · refine((WeightCap.var _).scal _).mono ?_
   rename_i he
   fin_cases k<;>fin_cases i<;>fin_cases j <;>
    first | exact absurd he Dp | norm_num[cost,wt,group,colour,Fin.ext_iff]
 exact WeightCap.zero
def drive(h:Regular V i p)(k:Fin 2):Motion (cost k) 18634 K where
 base:=pderiv i p
 drift:=0
 vector:=Motion.topStep i (stride i) p
 low:=((h.cap k).pd i).mono (Nat.sub_le ..)
 low':=WeightCap.zero
 steps:=by
  intro j
  rw[Motion.topStep]
  split
  next he=>
   subst j
   have ha:WeightCap (cost k) (18634+cost k i) (along (stride i) p):=by
    apply(((h.cap k).via (dotC_support p)).mono (Nat.le_add_right ..)).add
    exact WeightCap.sum fun q _=>(h.cap k).pd_mul q (stride_cost k i q)
   exact ha.neg.mono (add_comm ..).le
  · have hw:cost k i≤484:=by
     unfold cost colour
     split<;>simp[wsz]
    exact((stride_cost k i j).mul ((h.cap k).pd i)).mono (by omega)
end Koala73.Slices.Orbit.Sail
end
end
section
set_option maxHeartbeats 520000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Sail
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable{r:I→K}{g:Decoders}{t:Finset K}{a d m n:ℕ}{z:K}
variable{V:Cloud g t}{i:J}{p:Series}
open Motion
theorem square_path(h:Regular V i p)(ht:z∈V.labels):
  (drive h 0).square.Path (curve i g z):=by
 let x:=curve i g z
 let v:=stride i
 have hi:v i=0:=stride_zero i
 have hs:∀j,j≠i→eval x (v j)=Polynomial.derivative (x j):=stride_eval i g z
 have hz:eval x p=0:=curve_zero h ht
 apply on_square
 intro j
 change eval x (topStep i v p j)=eval x (pderiv i p)*_
 rw[topStep]
 split
 next hu=>
  subst j
  let u:=fun t=>(C (Polynomial.derivative (x t)):Series)
  have he:=along_eval u x (by simp[u]) p
  rw[hz,map_zero,along,map_add,map_sum] at he
  rw[map_neg,along,map_add,map_sum]
  rw[←Finset.add_sum_erase _ _ (Finset.mem_univ i)] at he ⊢
  have hsum:(∑j∈univ.erase i,eval x (pderiv j p*v j)) =
    ∑j∈univ.erase i,eval x (pderiv j p*u j):=by
   refine sum_congr rfl fun j hj=> ?_
   rw[map_mul,map_mul,hs _ (mem_erase.mp hj).1]
   simp[u]
  rw[hi,mul_zero,map_zero,zero_add,hsum]
  rw[map_mul,show eval x (u i)=Polynomial.derivative (x i) by simp[u]] at he
  linear_combination -he
 next hn=>rw[map_mul,hs _ hn,mul_comm]
def clamp(i:J):Forms →ₐ[Generic] Forms:=
 aeval fun j=>if j.val≤ i.val then MvPolynomial.X j else 0
theorem clamp_price(i:J){w:J→ℕ}{m:ℕ}{q:Forms}
  (h:WeightCap w m q):WeightCap w m (clamp i q):=by
 refine h.substitute (clamp i).toRingHom ?_ ?_
 · intro c;change WeightCap w 0 (clamp i (C c))
   rw[clamp,aeval_C];exact WeightCap.const _
 · intro j;change WeightCap w (w j) (clamp i (MvPolynomial.X j))
   rw[clamp,aeval_X];split
   · exact WeightCap.var _
   · exact WeightCap.zero
theorem clamp_apply(i:J)(z:K)(f:Decoders)(q:Series):
  eval (atJet f z) (clamp i (gen q))=toGeneric (eval (curve i f z) q):=by
 induction q using MvPolynomial.induction_on with
 | C c=>simp[clamp,gen]
 | add q r hq hr=>rw[map_add,map_add,map_add,hq,hr,map_add,map_add]
 | mul_X q j hq=>
  rw[map_mul,map_mul,map_mul,hq,map_mul,map_mul,eval_X,gen,map_X,clamp,aeval_X]
  have h:atJet f z j=toGeneric (jet f z j):=by rfl
  unfold curve
  split<;>simp[h]
def gate(i:J)(p:Series):=gen ((pderiv i p)^2)
def factor(i:J)(p:Series)(g:Decoders)(z:K):=eval (atJet g z) (gate i p)
theorem gate_cost(h:Regular V i p):Bound 37268 (gate i p):=
 fun k=>((((h.cap k).pd i).mono (Nat.sub_le ..)).pow 2).mapped toGeneric
theorem gate_active(h:Regular V i p):gate i p∉V.locus:=by
 intro hm
 rw[gate,map_pow,pow_two] at hm
 exact h.diff ((V.prime.mem_or_mem hm).elim id id)
theorem factor_eq(h:Regular V i p)(z:K):
  toGeneric (eval (curve i g z) (drive h 0).square.base)=factor i p g z:=by
 change toGeneric (eval (curve i g z) ((pderiv i p)^2))=_
 rw[factor,gate,to_curve,map_pow,map_pow,map_pow,map_pow]
 have hv:∀j∈(pderiv i p).vars,j.val≤ i.val:=by
  intro j hj
  apply h.last
  rw[←vars_map_of_injective _ injGeneric] at hj ⊢
  rw[←pderiv_map] at hj
  exact partial_vars hj
 rw[curve_eq hv]
end Koala73.Slices.Orbit.Sail
end
end
section
set_option maxHeartbeats 720000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Sail
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable{r:I→K}{g:Decoders}{t:Finset K}{a d m n:ℕ}{z:K}
variable{V:Cloud g t}{i:J}{p:Series}
def traceJet(h:Regular V i p)(j:ℕ):Series:=
 (drive h 0).square.follow (MvPolynomial.X 0) j
theorem trace_cost(h:Regular V i p)(j:ℕ):
  Bound (18634+j*37268) (traceJet h j):=
 by
  intro k
  have he:traceJet h j=(drive h k).square.follow (MvPolynomial.X 0) j:=by
   unfold traceJet
   induction j with
   | zero=>rfl
   | succ j ih=>rw[Motion.follow,Motion.follow,ih];rfl
  rw[he]
  exact(drive h k).square.follow_bound (m:=18634) ((WeightCap.var 0).mono (by
   unfold cost colour;split<;>simp[wt])) j
theorem trace_value(h:Regular V i p)(j:ℕ)(hz:z∈V.labels):
  toGeneric (eval (curve i g z) (traceJet h j)) =
   factor i p g z^j*toGeneric (Polynomial.derivative^[j] (g z)):=by
 have he:curve i g z 0=g z:=by simp[curve,jet0]
 rw[traceJet,Motion.follow_apply _ (square_path h hz),eval_X,he,map_mul,map_pow,factor_eq]
def reader(h:Regular V i p)(m j:ℕ):Forms:=
 C (toGeneric (Polynomial.C (j.factorial:K)⁻¹)) *
  (gate i p^(m-j)*clamp i (gen (traceJet h j)))
theorem reader_cost(h:Regular V i p){j:ℕ}(hj:j≤ m):
  Bound (18634+m*37268) (reader h m j):=by
 intro k
 have hc:=(trace_cost h j k).mapped toGeneric
 refine((((gate_cost h k).pow (m-j)).mul (clamp_price i hc)).mono ?_).scal _
 omega
theorem reader_apply(h:Regular V i p){j:ℕ}(hj:j≤ m)
  (hm:m<2130706433)(hz:z∈V.labels):
  eval (atJet g z) (reader h m j) =
   factor i p g z^m*toGeneric (Polynomial.hasseDeriv j (g z)):=by
 rw[reader,map_mul,eval_C,map_mul,map_pow,clamp_apply,trace_value h j hz,
  ←hasse_from_iterate (Early.fac7 (hj.trans_lt hm)),map_mul]
 have he:=Nat.sub_add_cancel hj
 conv_rhs=>lhs;rw[←he,pow_add]
 unfold factor
 ring
end Koala73.Slices.Orbit.Sail
end
end
section
set_option maxHeartbeats 890000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Sail
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable{r:I→K}{g:Decoders}{t:Finset K}{a d m n:ℕ}{z:K}
variable{V:Cloud g t}{i:J}{p:Series}
namespace Grid
variable(V:Cloud g t)
theorem dim_locus:dim V.locus=dim V.P:=by
 rw[locus,down_dim _ wpos]
 let g:Forms ⧸ V.floor →ₐ[Generic] ProductRing ⧸ V.P:=
  Ideal.quotientMapₐ V.P (lineLift group) le_rfl
 have hg (p:Forms):g (Ideal.Quotient.mk V.floor p) =
   Ideal.Quotient.mk V.P (lineLift group p):=rfl
 apply(natDegree_affineHilbertPolynomial_eq_of_finite_of_injective g _ _).symm
 · apply RingHom.Finite.of_surjective
   intro a
   obtain⟨P,rfl⟩:=Ideal.Quotient.mk_surjective a
   refine⟨Ideal.Quotient.mk V.floor (seg group P),?_⟩
   exact(Ideal.Quotient.eq.mpr (V.dense.graph_mod V.one_lt V.large P)).symm
 · intro a b hab
   obtain⟨u,rfl⟩:=Ideal.Quotient.mk_surjective a
   obtain⟨v,rfl⟩:=Ideal.Quotient.mk_surjective b
   rw[hg,hg,Ideal.Quotient.eq] at hab
   rw[Ideal.Quotient.eq]
   change lineLift group (u-v)∈V.P
   rwa[map_sub]
end Grid
def live(V:Cloud g t)(i:J)(p:Series):=
 V.labels.filter (fun z=>factor i p g z≠0)
theorem has_live(h:Regular V i p):(live V i p).Nonempty:=by
 by_contra hn
 refine gate_active h (V.identity (gate_cost h) Dp (fun z hz=> ?_))
 by_contra he
 exact hn ⟨z,mem_filter.mpr ⟨hz,he⟩⟩
theorem varied(h:Regular V i p)(a₀:K):
  ∃y∈live V i p,g y≠g a₀:=by
 by_contra! hn
 have hp (j:J):MvPolynomial.X j-C (atJet g a₀ j)∈V.locus:=by
  let q:Forms:=MvPolynomial.X j-C (atJet g a₀ j)
  have hc:Bound 484 q:=fun k=>
   ((WeightCap.var _).mono (by unfold cost colour;split<;>simp[wsz])).sub ((WeightCap.const _).mono Dp)
  have he:gate i p*q∈V.locus:=by
   apply V.identity (n:=37268+484) (fun k=>(gate_cost h k).mul (hc k)) Dp
   intro y hy
   rw[map_mul]
   by_cases hf:factor i p g y=0
   · exact mul_eq_zero_of_left hf _
   have hh:=hn y (mem_filter.mpr ⟨hy,hf⟩)
   have hx:atJet g y=atJet g a₀:=by funext l;simp[atJet,jet,hh]
   unfold q
   rw[map_sub,eval_X,eval_C,hx,sub_self,mul_zero]
  exact(V.prime.mem_or_mem he).resolve_left (gate_active h)
 have hs:zeroLocus Generic V.locus⊆{atJet g a₀}:=by
  intro x hx
  apply Set.mem_singleton_iff.mpr
  funext j
  simpa[sub_eq_zero] using hx _ (hp j)
 have he:=(finite_zeroLocus_iff_natDegree_affineHilbertPolynomial_eq_zero V.locus).mp
  ((Set.finite_singleton _).subset hs)
 exact V.dense.positive.ne' (V.dim_locus.symm.trans he)
end Koala73.Slices.Orbit.Sail
end
end
section
set_option maxHeartbeats 780000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Screen
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable{r:I→K}{g:Decoders}{t u:Finset K}{a d m n:ℕ}{z:K}
variable{J:Type}{x:K→J→Generic}
variable{B:Forms J}{G:ℕ→Forms J}
local instance (priority:=high):DecidableEq I:=Classical.typeDecidableEq _
variable{P:Ideal (Forms J)}{v:J→ℕ}{s:ℕ}
theorem varying[Finite J](hp:0<dim P)(x:K→J→Generic):
  ∃i:J, ∀y:K,MvPolynomial.X i-C (x y i)∉P:=by
 by_contra! he
 choose f hf using he
 have hs:zeroLocus Generic P⊆{fun i=>x (f i) i}:=by
  intro y hy
  apply Set.mem_singleton_iff.mpr
  funext i
  simpa[sub_eq_zero] using hy _ (hf i)
 have he:=(finite_zeroLocus_iff_natDegree_affineHilbertPolynomial_eq_zero P).mp
  ((Set.finite_singleton _).subset hs)
 exact hp.ne' he
end Koala73.Slices.Orbit.Screen
end
end
section
set_option maxHeartbeats 770000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable{F:Type*} [Field F]
local notation "η" => algebraMap (Polynomial F) (FractionRing (Polynomial F))
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
local notation "π₁" => (mapRingHom η)
open Koala73.Square
variable{r H e g:ℕ}{P:Polynomial (Polynomial (Polynomial F))}{R S:Polynomial (Polynomial F)}
variable{m p d n E:ℕ}{q b:Polynomial (Polynomial (Polynomial F))}{s S:Finset F}
local notation "L₀" => FractionRing (Polynomial F)
local notation "τ" => algebraMap (Polynomial L₀) (FractionRing (Polynomial L₀))
variable{U:F[X]}{M A:ℕ}{f:F→F[X]}
structure ScaleCap(F:Type*) [Field F] [Fintype F] (p M n E e d:ℕ):Prop where
 fac:M<p
 bound:2*M*d≤n+2*E
 expr:M*(n+E)+M*E≤e+M*M*d
 characteristic:e<p
 large:e*(2*M)<Fintype.card F
theorem scale_bridge{M:ℕ}(hh:2*M*d≤n+2*E)
  (he:M*(n+E)+M*E≤e+M*M*d)(hm:m≤M):
  m*(n+E)+m*E≤e+m*m*d:=by
 have hw:(M+m)*d≤n+2*E:=(Nat.mul_le_mul_right _ (by omega:M+m≤2*M)).trans hh
 have hz:=Nat.mul_le_mul_left (M-m) hw
 zify [hm] at hz he ⊢
 linarith only[hz,he]
variable[Fintype F][CharP F p]
theorem scale_bill(hc:ScaleCap F p M n E e d)(hn:S.card≤n)(hu:U.natDegree≤n)
  (ht:Instance S U f s A d)(hr:Rooted q s f)
  (he:q.natDegree=m)(hm:0< m)(hM:m≤M)
  (hx:Fit q E d)(hz:∀i,narrow (q.coeff i) H)
  (hy:resultant q (derivative q) m m≠0)(hb:resultant q (fleck q) m m≠0)
  (hi:Top q s f d):s.card*(A-d)≤priceTag M e (A-d)*H:=by
 let P:=board m S U q
 let v:=fun z:F=>(cert q m).map (evalRingHom z)=0
 let a:=s.filter v
 let b:=s.filter fun z=> ¬v z
 have ha:a.card≤(4*M+1)*H:=
  ((cert_narrow hz).few (cert_ne he hm hy hb) s).trans
   (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hM) _))
 have hp:b.card*(A-d)≤2*e*(2*M*H):=by
  by_cases hv:b.Nonempty
  · obtain⟨z,hz'⟩:=hv
    have hz₀:(cert q m).map (evalRingHom z)≠0:=(mem_filter.mp hz').2
    obtain⟨hdeg,hsep,_⟩:=spec_deg he hm hz₀
    have hP:P≠0:=by
     have hw:specialize P z≠0:=by
      rw[show P=board m S U q from rfl,read_board,←seed_eq]
      exact seed_ne (U:=U) hdeg hm (nodes_ne S) hsep
     exact fun h=>hw (by rw[h,specialize,Polynomial.map_zero])
    have hPx (i:ℕ):(P.coeff i).natDegree≤e:=
     seed_graded (A:=Polynomial F) (n:=n) (m:=m) (P:=q) (E:=E) (e:=e) (d:=d) (l:=(nodes S).map C) (U:=U.map C) hx
      (natDegree_map_le.trans ((nodes_deg S).le.trans hn))
      (natDegree_map_le.trans hu) (scale_bridge hc.bound hc.expr hM) i
    have hPz (i:ℕ):narrow (P.coeff i) (2*M*H):=
     ((Size.deg F).lift.lift.up
      (seed_height (m:=m) (H:=H) (q:=q) (Size.deg F) (constant_height (nodes S)) (constant_height U) hz)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hM))) i
    obtain⟨hd,hx',hz''⟩:=split_bounds hP hPx hPz
    have hww:P.primPart.natDegree≤2*M:=by
     rw[natDegree_primPart]
     exact(seed_width (m:=m) (q:=q) (l:=(nodes S).map C) (U:=U.map C)).trans (Nat.mul_le_mul_left 2 hM)
    apply total (isPrimitive_primPart P) hx' hz''
     ((Nat.mul_le_mul_left e hww).trans_lt hc.large)
    intro w hw
    obtain⟨hw',hc'⟩:=mem_filter.mp hw
    obtain⟨T,hT,hA,ht'⟩:=ht.rich w hw'
    obtain⟨h₁,h₂⟩:=due (hM.trans_lt hc.fac) he hm hy
     (hd.trans_lt hc.characteristic) (show P=board m S U q from rfl) (z:=w) hc'
     hT ht' (hr w hw') (hi w hw' (by rwa[he]))
    exact⟨h₁,Nat.sub_le_iff_le_add.mpr (hA.trans h₂)⟩
  simp[not_nonempty_iff_eq_empty.mp hv]
 have hcard:a.card+b.card=s.card:=card_filter_add_card_filter_not ..
 rw[←hcard,add_mul,add_comm,priceTag,add_mul]
 exact Nat.add_le_add (by rwa[mul_assoc (2*e)]) (by
  rw[mul_right_comm]
  exact Nat.mul_le_mul_right _ ha)
end Koala73.Polar
end
end
end
end GroupLegacyPart211
section GroupLegacyPart212
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable{F:Type*} [Field F]
local notation "η" => algebraMap (Polynomial F) (FractionRing (Polynomial F))
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
local notation "π₁" => (mapRingHom η)
open Koala73.Square
variable{r H e g:ℕ}{P:Polynomial (Polynomial (Polynomial F))}{R S:Polynomial (Polynomial F)}
variable{m p d n E:ℕ}{q b:Polynomial (Polynomial (Polynomial F))}{s S:Finset F}
local notation "L₀" => FractionRing (Polynomial F)
local notation "τ" => algebraMap (Polynomial L₀) (FractionRing (Polynomial L₀))
variable{M A:ℕ}{U:F[X]}{f:F→F[X]}{c z:F}
variable[Fintype F][CharP F p]
theorem scale_flat(hc:ScaleCap F p M n E e d)(hn:S.card≤n)
  (ht:Instance S U f s A d)(hr:Rooted q s f)
  (he:q.natDegree=m)(hm:0< m)(hM:m≤M)
  (hx:Fit q E d)(hz:∀i,narrow (q.coeff i) H)
  (hy:resultant q (derivative q) m m≠0)(hb:resultant q (fleck q) m m≠0)
  (hcard:n+4*M*E+s.card*E<Fintype.card F):
  s.card*(A-d)≤priceTag M e (A-d)*H:=by
 let t:=resultant q (derivative q) m m*resultant q (fleck q) m m
 have ht':t.natDegree≤4*M*E:=by
  let v:=Size.deg F[X]
  have hq:v.lift.ok q E:=hx.limit
  have h₁:=v.res m m hq (v.der_ok hq)
  have h₂:=v.res m m hq (show v.lift.ok (fleck q) E from hx.fleck_ok.limit)
  apply le_trans (v.mul h₁ h₂)
  rw[show m*E+m*E+(m*E+m*E)=4*m*E by ring]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hM)
 have hw (z:F) (hz:z∈s):(slope q f z).natDegree≤E:=by
  have hk:Fit (specialize q z) E d:=hx.mapping (evalRingHom z)
  exact(hk.dy.eval_le (ht.deg z hz)).trans (Nat.sub_le _ _)
 obtain⟨c,hcs,hc₁,hc₂⟩:=choose_point t (s:=s) (slope q f) (mul_ne_zero hy hb)
  ht' hw (S:=S) (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn _) _) hcard)
 obtain⟨S',U',hS',hU',htm⟩:=ht.move hcs
 have hp:(speed F) (C c)=0:=by rw[speed_eq,derivative_C]
 have hv:=hx.shifting (C c)
 have hz':∀i,narrow ((shift E d (C c) q).coeff i) H:=
  (Size.deg F).shift_ok (q:=q) (E:=E) (d:=d) (c:=C c) (natDegree_C _).le hz
 dsimp only[t] at hc₁
 rw[eval_mul] at hc₁
 refine scale_bill hc (hS'.le.trans hn) (hU'.trans hn) htm (hr.move hx ht.deg c)
  (shift_deg.trans he) hm hM hv hz' ?_ ?_
  (make_top hx (hm.trans_eq he.symm) hr ht.deg hc₂)
 · intro h
   apply(left_ne_zero_of_mul hc₁)
   rw[←shift_sep (c:=C c) hx,h,eval_zero]
 intro h
 apply(right_ne_zero_of_mul hc₁)
 rw[fleck,←shift_check hx hp]
 rw[fleck] at h
 rw[h,eval_zero]
end Koala73.Polar
end
end
end GroupLegacyPart212
section GroupLegacyPart213
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit false
set_option maxHeartbeats 370000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
variable{F:Type*} [Field F]
local notation "η" => algebraMap (Polynomial F) (FractionRing (Polynomial F))
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
local notation "π₁" => (mapRingHom η)
open Koala73.Square
variable{r H e g:ℕ}{P:Polynomial (Polynomial (Polynomial F))}{R S:Polynomial (Polynomial F)}
variable{m p d n E:ℕ}{q b:Polynomial (Polynomial (Polynomial F))}{s S:Finset F}
local notation "L₀" => FractionRing (Polynomial F)
local notation "τ" => algebraMap (Polynomial L₀) (FractionRing (Polynomial L₀))
variable{M A:ℕ}{U:F[X]}{f:F→F[X]}{c z:F}
variable[Fintype F][CharP F p][Fact p.Prime]
theorem scale_cost(hc:ScaleCap F p M n E e d)(hn:S.card≤n)
  (hle:highZ q≤H):Pays M n E e A d S U q:=by
 induction H using Nat.strong_induction_on generalizing q with
 | ind H ih=>
  apply pay_all _ hle
  intro r hir hH
  by_cases hy:r.natDegree=0
  · exact pay_const hy
  by_cases hz:highZ r=0
  · exact pay_fixed hz
  intro hne hM hw t g ht hr hcard
  by_cases hflat:fleck r=0
  · have hp:p.Prime:=Fact.out
    obtain⟨b,hb⟩:=pull_back hflat hp.ne_zero
    have hh:=pull_cost hb hp.one_lt (Nat.pos_of_ne_zero hz)
    obtain⟨hwb,hdb⟩:=pull_fit hb hp.pos hw
    have hnb:b≠0:=by
     intro h
     rw[h,Polynomial.map_zero] at hb
     exact hne hb.symm
    let u:=frobenius F p
    have hi:Function.Injective u:=frobenius_inj F p
    have htu:=ht.relabel u hi
    have hrt:Rooted b (t.image u) (g ∘ Function.invFun u):=by
     intro z hzt
     obtain⟨x,hx,rfl⟩:=mem_image.mp hzt
     rw[Function.comp_apply,Function.leftInverse_invFun hi]
     change eval (g x) (specialize b (x^p))=0
     rw[pull_eval hb]
     exact hr x hx
    have hu:=ih (highZ b) (hh.trans_le hH) (q:=b) le_rfl hnb
     (hdb.le.trans hM) hwb htu hrt (by rwa[card_image_of_injective _ hi])
    rw[card_image_of_injective _ hi,hdb] at hu
    exact hu.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hh.le) _)
  have hm:=Nat.pos_of_ne_zero hy
  have hmp:r.natDegree<p:=
   hM.trans_lt hc.fac
  exact(scale_flat hc hn ht hr rfl hm hM hw (highZ_le.mp le_rfl)
   (test_y hir hm hmp) (test_z hir hm hflat) hcard).trans (Nat.le_add_right _ _)
theorem scale_bound(hc:ScaleCap F p M n E e d)(hn:S.card≤n)
  (ht:Instance S U f s A d)(hr:Rooted q s f)
  (hq:q≠0)(hM:q.natDegree≤M)(hx:Fit q E d)
  (hz:∀i,narrow (q.coeff i) H)
  (hcard:n+4*M*E+s.card*E<Fintype.card F):
  s.card*(A-d)≤priceTag M e (A-d)*H+M*(A-d):=by
 have h:=highZ_le.mpr hz
 have ht':=scale_cost hc hn h hq hM hx ht hr hcard
 exact ht'.trans (Nat.add_le_add (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_right _ hM))
end Koala73.Polar
end
end
end GroupLegacyPart213
section GroupLegacyPart214
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
section
set_option autoImplicit false
section
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
open Koala73.Square
variable{F:Type*} [Field F]{m n E M b s d H k w:ℕ}
local notation "Bi" => Polynomial (Polynomial F)
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable{w' A a p e:ℕ}{S t:Finset F}{U:F[X]}{g:F→F[X]}
variable{D:F[X]}{α β:Polynomial (Polynomial F)}{v:Source F M E d H}
variable{P Q:Post F}
structure ScaleProfile(p N L n b A d m s M E H e:ℕ):Prop where
 available:fastSpace M E d H n m b s 1 b p
 adequate:E≤ m*A+(s*b+s*b)
 live:0<E
 degree:M<p
 bound:2*M*d≤n+2*E
 expression:M*(n+E)+M*E≤e+M*M*d
 char:e<p
 field:e*(2*M)<N
 sites:n+4*M*E+L*E<N
 tight:priceTag M e (A-d)*H+M*(A-d)<L*(A-d)
theorem scale_impossible[Fintype F][CharP F p][Fact p.Prime]
  (ht:Instance S U g t A d)(hp:Works P 1 S t g)
  (hq:Works Q p S t g)(hc:IsCoprime P.D Q.D)
  (hF:Fast P.D P.α P.β 1)(hG:Fast Q.D Q.α Q.β p)
  (hh:Q.D.natDegree=P.D.natDegree)
  (h:ScaleProfile p (Fintype.card F) t.card S.card P.D.natDegree A d m s M E H e):False:=by
 have hcap:ScaleCap F p M S.card E e d:=
  ⟨h.degree,h.bound,h.expression,h.char,h.field⟩
 obtain⟨q,hn,hm,hf,hz,hr⟩:=generate_fast (m:=m) (s:=s) (M:=M) (E:=E) (H:=H) ht hp hq hc hF hG
  (by rw[hh];exact h.available) (by rw[hh];exact h.adequate) h.live
 exact h.tight.not_ge (scale_bound hcap le_rfl ht hr hn hm hf hz h.sites)
end Koala73.Polar
end
end
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
namespace BoundBox25
def fieldSize73:=(2130706433:ℕ)^6
def listSize73:=137259514797812246
def limitX(b:ℕ):=17*176547+50*b
def limitR(b a:ℕ):=25*(262144+limitX b)+25*limitX b-625*(131071+b-a)
theorem toll_c(n H:ℕ):toll 25 H n 17 0=153*n*(H+1):=by
 rw[toll_formula,mul_zero,add_zero,show(∑i:Fin 17,(17-i.val))=153 by decide+kernel]
theorem toll_p(b H p:ℕ)(h:25*p≤H):feeFast 25 H b 25 p=325*b*(H+1)+2925*b*p:=by
 exact fast_exact (t:=2600) h Kq Kq Kq
theorem supply_lower(E d H:ℕ):
  26*E*(H+1)≤ supply 25 E d H+325*d*(H+1):=
 supply_floor (M:=25) Kq E d H
theorem room_enough(b a H:ℕ)
  (hh:25*2130706433≤H)
  (hc:153*262144*(H+1)+(325*b*(H+1)+2925*b*1+
    (325*b*(H+1)+2925*b*2130706433))+325*(131071+b-a)*(H+1)<26*limitX b*(H+1)):
  fastSpace 25 (limitX b) (131071+b-a) H 262144 17 b 25 1 b 2130706433:=by
 rw[fastSpace,toll_c,toll_p b H 1 (by omega),toll_p b H _ hh]
 exact Nat.add_lt_add_iff_right.mp (hc.trans_le (supply_lower ..))
def Covers(b a H:ℕ):=
  ScaleProfile 2130706433 fieldSize73 listSize73 262144 b 176547
   (131071+b-a) 17 25 25 (limitX b) H (limitR b a)
theorem range_checks{b a:ℕ}(hl:15092≤b+a)(hu:b+a≤15541)(ha:a≤b+3464):
  ∃H,Covers b a H:=by
 by_cases h15104:b≤15104
 · refine⟨404500000000,room_enough _ _ _ Dp ?_,?_,?_,by decide,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only[fieldSize73,listSize73,limitX,limitR,priceTag]<;>omega
 by_cases h15149:b≤15149
 · refine⟨402300000000,room_enough _ _ _ Dp ?_,?_,?_,by decide,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only[fieldSize73,listSize73,limitX,limitR,priceTag]<;>omega
 refine⟨395500000000,room_enough _ _ _ Dp ?_,?_,?_,by decide,?_,?_,?_,?_,?_,?_⟩ <;>
  simp only[fieldSize73,listSize73,limitX,limitR,priceTag]<;>omega
end BoundBox25
end Koala73.Polar
end
end
section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable{u:Words}{f g:Decoders}{s t:Finset K}{a b n:ℕ}
open Twin
variable{P Q R:Form3}{z:K}{i:I}
variable{E:Type} [CommRing E]
variable{w y c:K}{B V:Polynomial K}{r:I→K}{F:Decoders}
namespace Chord
variable(h:Chord r g t B V F a w)
open Koala73.Polar
include h
theorem scale_joint(hl:137259514797812248≤t.card):B.natDegree+a≤15091:=by
 by_contra! hb
 obtain⟨H,hc⟩:=BoundBox25.range_checks hb h.pocket_limit h.price
 obtain⟨u,hu,he⟩:=Finset.exists_subset_card_eq (show 137259514797812246≤t.card by omega)
 obtain⟨U,ht⟩:=h.sharp_packets hu
 have hv:Fintype.card K=fieldSize73:=Sol1.C64.native_field_card
 have hm:(secondary B V F w).D.natDegree=(primary B V F w).D.natDegree:=
  turn_degree _
 have hq:ScaleProfile p (Fintype.card K) u.card arena.card
   (primary B V F w).D.natDegree 176547 (131071+B.natDegree-a) 17 25 25
   (BoundBox25.limitX B.natDegree) H (BoundBox25.limitR B.natDegree a):=by
  rw[size_arena,hv,he]
  exact hc
 exact scale_impossible ht (h.primary_works hu) (h.secondary_works hu) h.sep h.primary_fast h.secondary_fast hm hq
end Chord
end Koala73.Slices.Orbit
end
end
section
set_option maxHeartbeats 240000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Koala73.Slices.Orbit.Sail
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable{r:I→K}{g:Decoders}{t:Finset K}{a d m n:ℕ}{z:K}
theorem fee_simple{p:Series}(h:∀e∈p.support,e 0≤242∧e 1+2*e 2≤77):
  Bound 18634 p:=by
 intro k e he
 obtain⟨hx,hy⟩:=h e he
 rw[Finsupp.weight_eq_sum]
 rw[Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_zero]
 simp only[smul_eq_mul]
 fin_cases k<;>simp[cost,colour,wt,group,Fin.ext_iff]<;>omega
end Koala73.Slices.Orbit.Sail
end
end
section
set_option maxHeartbeats 1200000
section
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable{u:Words}{f g h:Decoders}{s t:Finset K}{a b n:ℕ}
open Twin
variable{P Q R:Form3}{z:K}{i:I}
variable{E:Type} [CommRing E]
open Filtration
open scoped Polynomial
variable{r:I→K}{d D:ℕ}
def pin:K →+* Generic:=toGeneric.comp Polynomial.C
def pins:I ↪ Generic:=P1.node.trans ⟨pin,pin.injective⟩
def strand(d:ℕ)(g:Decoders)(z:K)(i:Fin (d+1)):=
 toGeneric (Polynomial.hasseDeriv i.val (g z))
theorem strand_eq(d:ℕ)(g:Decoders)(z:K):
  jets d (toGeneric Polynomial.X) ((g z).map pin)=strand d g z:=by
 funext i
 rw[jets,Polynomial.hasseDeriv_map,pin,centre_eval];rfl
theorem pins_away(i:I):pins i≠toGeneric Polynomial.X:=
 fun he=>Polynomial.X_ne_C (P1.node i) (injGeneric he.symm)
theorem Packet.strand_inj(hg:Packet r g t a)(d:ℕ):
  Set.InjOn (strand d g) (t:Set K):=by
 intro x hx y hy he
 have hu:=congrFun he 0
 simp only[strand,Fin.val_zero,Polynomial.hasseDeriv_zero,LinearMap.id_apply] at hu
 exact hg.inj hx hy (injGeneric hu)
end Koala73.Slices.Orbit
end
end
section
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Ridge
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable{r:I→K}{g:Decoders}{t:Finset K}{a d m n:ℕ}{z:K}
variable{k:ℕ}
local notation "J" => Fin (k+1)
local notation "Series" => MvPolynomial (Fin (k+1)) (Polynomial K)
local notation "Forms" => MvPolynomial (Fin (k+1)) Generic
local notation "At" => (Fin (k+1) → Generic)
abbrev Trio:=MvPolynomial (Fin 3) (Polynomial K)
end Koala73.Slices.Orbit.Ridge
end
end
end
end
section
section Merged_R6960MarkedSheet
open scoped BigOperators
open Finset
namespace Lower6960.MarkedSheet
theorem omission{G I:Type*} [Group G][Fintype G][Fintype I][MulAction G I]
  [MulAction.IsPretransitive G I][DecidableEq I](S:Finset I)(point:I):
  Fintype.card I*(∑g:G,if g•point∉S then 1 else 0:ℕ) =
   Fintype.card G*(Fintype.card I-S.card):=by
 classical
 let misses (x:I):ℕ:= ∑g:G,if g•x∉S then 1 else 0
 have const (x:I):misses x=misses point:=by
  obtain⟨h,ho⟩:=MulAction.exists_smul_eq G point x
  rw[←ho]
  dsimp only[misses]
  simp_rw [←mul_smul]
  exact Equiv.sum_comp (Equiv.mulRight h) (fun g:G=>if g•point∉S then (1:ℕ) else 0)
 have row (g:G):(∑x:I,if g•x∉S then 1 else 0:ℕ)=Fintype.card I-S.card:=by
  calc _= ∑x:I,if x∉S then (1:ℕ) else 0:=
        Equiv.sum_comp (MulAction.toPerm g) (fun x:I=>if x∉S then (1:ℕ) else 0)
     _=(univ \ S).card:=by
        simp only[Finset.sum_boole,Finset.sdiff_eq_filter,Nat.cast_id]
     _=_:=by rw[Finset.card_sdiff_of_subset (Finset.subset_univ _)];simp
 calc _= ∑_x:I,misses point:=by simp only[sum_const,card_univ,nsmul_eq_mul];rfl
    _= ∑x:I,misses x:=Finset.sum_congr rfl (fun x _=>(const x).symm)
    _= ∑g:G, ∑x:I,if g•x∉S then 1 else 0:=Finset.sum_comm
    _=_:=by simp_rw [row];simp
end Lower6960.MarkedSheet
end Merged_R6960MarkedSheet
end
end GroupLegacyPart214
end
section
set_option linter.all false
set_option Elab.async false
/- Moved unchanged from the Estuary series at 39db4b51 to shorten the import path. -/
set_option linter.unusedSectionVars false
/- Scale71 -/
section
set_option autoImplicit false
/- Two-pole bound at 178469 hits adapted from ScaleNum73 and ScaleTight73. -/
section
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar
open Polynomial Finset Module
open scoped Polynomial Classical
namespace Box71
def fieldSize73:=(2130706433:ℕ)^6
def listSize73:=137259514797812246
def limitX(b:ℕ):=17*178469+50*b
def limitR(b a:ℕ):=25*(262144+limitX b)+25*limitX b-625*(131071+b-a)
theorem toll_c(n H:ℕ):toll 25 H n 17 0=153*n*(H+1):=by
 rw[toll_formula,mul_zero,add_zero,show(∑i:Fin 17,(17-i.val))=153 by decide+kernel]
theorem toll_p(b H p:ℕ)(h:25*p≤H):feeFast 25 H b 25 p=325*b*(H+1)+2925*b*p:=by
 exact fast_exact (t:=2600) h Kq Kq Kq
theorem supply_lower(E d H:ℕ):
  26*E*(H+1)≤ supply 25 E d H+325*d*(H+1):=
 supply_floor (M:=25) Kq E d H
theorem room_enough(b a H:ℕ)
  (hh:25*2130706433≤H)
  (hc:153*262144*(H+1)+(325*b*(H+1)+2925*b*1+
    (325*b*(H+1)+2925*b*2130706433))+325*(131071+b-a)*(H+1)<26*limitX b*(H+1)):
  fastSpace 25 (limitX b) (131071+b-a) H 262144 17 b 25 1 b 2130706433:=by
 rw[fastSpace,toll_c,toll_p b H 1 (by omega),toll_p b H _ hh]
 exact Nat.add_lt_add_iff_right.mp (hc.trans_le (supply_lower ..))
def Covers(b a H:ℕ):=
  ScaleProfile 2130706433 fieldSize73 listSize73 262144 b 178469
   (131071+b-a) 17 25 25 (limitX b) H (limitR b a)
theorem upper{b a:ℕ}(hl:12246≤b+a)(hu:b+a≤15091):
  ∃H,Covers b a H:=by
 by_cases h12500:12500≤b+a
 · refine⟨400000000000,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only[fieldSize73,listSize73,limitX,limitR,priceTag]<;>omega
 by_cases h12300:12300≤b+a
 · refine⟨460000000000,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only[fieldSize73,listSize73,limitX,limitR,priceTag]<;>omega
 by_cases h12266:12266≤b+a
 · refine⟨480000000000,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only[fieldSize73,listSize73,limitX,limitR,priceTag]<;>omega
 by_cases h12250:12250≤b+a
 · refine⟨485000000000,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only[fieldSize73,listSize73,limitX,limitR,priceTag]<;>omega
 by_cases h12247:12247≤b+a
 · refine⟨485500000000,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only[fieldSize73,listSize73,limitX,limitR,priceTag]<;>omega
 refine⟨485700000000,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,?_,?_,?_,?_,?_,?_⟩ <;>
   simp only[fieldSize73,listSize73,limitX,limitR,priceTag]<;>omega
end Box71
end Koala73.Polar
end
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
open Twin Koala73.Polar
variable{g:Decoders}{t:Finset K}{a b:ℕ}
variable{w:K}{B V:Polynomial K}{r:I→K}{F:Decoders}
namespace Chord
theorem nr5B(h:Chord r g t B V F a w)(hm:∀z∈t,178469≤(marks r (g z)).card){s:Finset K}(hs:s⊆t):∃u:Polynomial K,
  Instance arena u g s 178469 (131071+B.natDegree-a):=by
 let u:=Lagrange.interpolate univ (P1.node:I→K) r
 refine⟨u,h.inj.mono hs,fun z hz=>h.degree z (hs hz),?_⟩
 intro z hz
 let T:=marks r (g z)
 refine⟨T.image (P1.node:I→K),image_mono _ (subset_univ T),?_,?_⟩
 · rw[card_image_of_injective _ P1.node.injective]
   exact hm z (hs hz)
 intro x hx
 obtain⟨j,hj,rfl⟩:=mem_image.mp hx
 exact(mem_filter.mp hj).2.trans
  (Lagrange.eval_interpolate_at_node r P1.node.injective.injOn (mem_univ _)).symm
theorem nv5W(h:Chord r g t B V F a w)(hmass:∀z∈t,178469≤(marks r (g z)).card)(hl:137259514797812248≤t.card)
  {m s M E H e:ℕ}
  (hc:ScaleProfile 2130706433 Box71.fieldSize73 137259514797812246 262144
   B.natDegree 178469 (131071+B.natDegree-a) m s M E H e):False:=by
 obtain⟨u,hu,he⟩:=Finset.exists_subset_card_eq (show 137259514797812246≤t.card by omega)
 obtain⟨U,ht⟩:=h.nr5B hmass hu
 have hv:Fintype.card K=Box71.fieldSize73:=Sol1.C64.native_field_card
 have hm:(secondary B V F w).D.natDegree=(primary B V F w).D.natDegree:=
  turn_degree _
 have hq:ScaleProfile p (Fintype.card K) u.card arena.card
   (primary B V F w).D.natDegree 178469 (131071+B.natDegree-a) m s M E H e:=by
  rw[size_arena,hv,he]
  exact hc
 exact scale_impossible ht (h.primary_works hu) (h.secondary_works hu) h.sep
  h.primary_fast h.secondary_fast hm hq
theorem nDz6(h:Chord r g t B V F a w)(hl:137259514797812248≤t.card)
  (hm:∀z∈t,178469≤(marks r (g z)).card):B.natDegree+a≤12245:=by
 by_contra! hb
 obtain⟨H,hc⟩:=Box71.upper hb (h.scale_joint hl)
 exact h.nv5W hm hl hc
end Chord
end Koala73.Slices.Orbit
end
end
section
set_option maxHeartbeats 950000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleBoard
open Polynomial Finset
open scoped Polynomial Classical
/- ScaleBoardDet73 -/
section
variable{m t:ℕ}{R:Type*} [CommRing R]{π:R}{P Q:R[X]}
def cost(m t:ℕ)(j:Fin (m+m)):ℕ:=
 j.addCases (fun l:Fin m=>t-l.val) (fun l:Fin m=>t-l.val)
theorem cost_sum(ht:t≤ m): ∑j,cost m t j=t*(t+1):=by
 rw[Fin.sum_univ_add]
 simp only[cost,Fin.addCases_left,Fin.addCases_right,←mul_two]
 exact Tangent.triangle ht
def exponent(m t:ℕ)(σ:Equiv.Perm (Fin (m+m)))(j:Fin (m+m)):ℕ:=
 2*t-(σ j).val-cost m t j
theorem total(ht:t≤ m)(σ:Equiv.Perm (Fin (m+m))):
  t^2≤ ∑j,exponent m t σ j:=by
 have he: ∑j,(2*t-(σ j).val)≤ ∑j,(exponent m t σ j+cost m t j):=
  sum_le_sum fun _ _=>by unfold exponent;omega
 rw[Equiv.sum_comp σ (fun i=>2*t-i.val),sum_add_distrib,cost_sum ht] at he
 have hh:=Tangent.triangle (n:=m+m) (u:=2*t) (by omega)
 nlinarith
theorem entry(hp:∀i,π^(t-i)∣P.coeff i)(hq:∀i,π^(t-i)∣Q.coeff i)
  (σ:Equiv.Perm (Fin (m+m)))(j:Fin (m+m)):
  π^(exponent m t σ j)∣P.sylvester Q m m (σ j) j:=by
 induction j using Fin.addCases with
 | left l=>
  simp only[sylvester,Matrix.of_apply,Fin.addCases_left,Set.mem_Icc,
   exponent,cost]
  split
  · exact(pow_dvd_pow π (by omega)).trans (hq _)
  exact dvd_zero _
 | right l=>
  simp only[sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc,
   exponent,cost]
  split
  · exact(pow_dvd_pow π (by omega)).trans (hp _)
  exact dvd_zero _
theorem square(ht:t≤ m)
  (hp:∀i,π^(t-i)∣P.coeff i)(hq:∀i,π^(t-i)∣Q.coeff i):
  π^(t^2)∣resultant P Q m m:=by
 rw[resultant,Matrix.det_apply]
 apply dvd_sum
 intro σ _
 have hd: ∏j,π^(exponent m t σ j)∣ ∏j,P.sylvester Q m m (σ j) j:=
  prod_dvd_prod_of_dvd _ _ fun j _=>entry hp hq σ j
 rw[prod_pow_eq_pow_sum] at hd
 have hu:=(pow_dvd_pow π (total ht σ)).trans hd
 rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hh | hh<;>simpa[hh] using hu
end
/- ScaleBoardRows73 -/
section
variable{A:Type*} [CommRing A]{π U l:A[X]}{y:A}
  {q:Polynomial (Polynomial A)}{t:ℕ}
theorem translated(q:Polynomial (Polynomial A))(y:A):
  taylor (C y) (byCoeff (speed A) q)=byCoeff (speed A) (taylor (C y) q):=by
 let:Differential A[X]:=⟨speed A⟩
 have hc (b:A[X]):byCoeff (speed A) (C b)=C (speed A b):=
  Differential.mapCoeffs_C b
 have hx:byCoeff (speed A) Polynomial.X=0:=Differential.mapCoeffs_X
 have he:=rule (e:=byCoeff (speed A)) (d:=speed A) hc q (Polynomial.X+C (C y))
 rw[map_add,hx,hc,speed_eq,derivative_C,map_zero,add_zero,mul_zero,add_zero] at he
 rw[taylor_apply,taylor_apply]
 simpa only[algebraMap_eq,eval_map,comp] using he.symm
theorem x_contact(hp:∀i,π^(t-i)∣(taylor (C y) q).coeff i)(j:ℕ):
  π^(t-j-1)∣(taylor (C y) (byCoeff (speed A) q)).coeff j:=by
 rw[translated,byCoeff_at,speed_eq]
 exact pow_sub_one_dvd_derivative_of_pow_dvd (hp j)
theorem y_contact(hp:∀i,π^(t-i)∣(taylor (C y) q).coeff i)(j:ℕ):
  π^(t-j-1)∣(taylor (C y) (derivative q)).coeff j:=by
 have he:taylor (C y) (derivative q)=derivative (taylor (C y) q):=by
  rw[taylor_apply,taylor_apply,Polynomial.derivative_comp,derivative_add,derivative_X,
   derivative_C,add_zero,one_mul]
 rw[he,coeff_derivative,Nat.sub_sub]
 exact dvd_mul_of_dvd_left (hp (j+1)) _
theorem restore(hl:π∣l)(hp:∀i,π^(t-i-1)∣(taylor (C y) q).coeff i)(j:ℕ):
  π^(t-j)∣(taylor (C y) (C l*q)).coeff j:=by
 rw[taylor_mul,taylor_C,coeff_C_mul]
 apply(pow_dvd_pow π (show t-j≤t-j-1+1 by omega)).trans
 rw[pow_succ']
 exact mul_dvd_mul hl (hp j)
theorem target(hu:π∣C y-U)(hp:∀i,π^(t-i-1)∣(taylor (C y) q).coeff i)
  (j:ℕ):π^(t-j)∣(taylor (C y) ((Polynomial.X-C U)*q)).coeff j:=by
 rw[taylor_mul,map_sub,taylor_X,taylor_C,add_sub_assoc,←map_sub,add_mul,coeff_add]
 apply dvd_add
 · cases j with
   | zero=>simp
   | succ j=>
    rw[coeff_X_mul,←Nat.sub_sub]
    exact hp j
 rw[←taylor_C (C y) (C y-U),←taylor_mul]
 exact restore hu hp j
end
/- ScaleBoardSeed73 -/
section
variable{A:Type*} [CommRing A]{π U l:A[X]}{y:A}
  {q:Polynomial (Polynomial A)}{t m:ℕ}
theorem lifted{B:Type*} [CommRing B]{p:B[X]}{v b:B}(j:ℕ)
  (hp:b^(t-j)∣(taylor v p).coeff j):
  (C b)^(t-j)∣(taylor (C v) (p.map C)).coeff j:=by
 rw[←map_taylor,coeff_map,←map_pow]
 exact map_dvd C hp
theorem rows{B:Type*} [CommRing B]{a b c:B[X]}{r v:B}
  (ha:∀i,r^(t-i)∣(taylor v a).coeff i)
  (hb:∀i,r^(t-i)∣(taylor v b).coeff i)
  (hc:∀i,r^(t-i)∣(taylor v c).coeff i)(j:ℕ):
  (C r)^(t-j)∣(taylor (C v) (cubic a b c 0)).coeff j:=by
 simp only[cubic,Polynomial.map_zero,zero_mul,add_zero,map_add,taylor_mul,taylor_C,
  coeff_add,coeff_mul_C]
 exact dvd_add (dvd_add (lifted j (ha j)) (dvd_mul_of_dvd_left (lifted j (hb j)) _))
  (dvd_mul_of_dvd_left (lifted j (hc j)) _)
theorem local_charge[IsDomain A](he:q.natDegree=m)(hm:0< m)(ht:t≤ m)
  (hl:π∣l)(hu:π∣C y-U)(hp:∀i,π^(t-i)∣(taylor (C y) q).coeff i):
  C (π^(t^2))∣seed m l U q:=by
 have hd:=natDegree_derivative_le q
 rw[he] at hd
 have he':=(natDegree_map_eq_of_injective C_injective q).trans he
 have hc:(cubic ((Polynomial.X-C U)*derivative q) (C l*byCoeff (speed A) q)
   (C l*derivative q) 0).natDegree≤ m:=by
  apply cubic_le
  · apply natDegree_mul_le.trans
    rw[natDegree_X_sub_C]
    omega
  · exact(natDegree_C_mul_le ..).trans ((byCoeff_le _ _).trans_eq he)
  · exact(natDegree_C_mul_le ..).trans (hd.trans (Nat.sub_le ..))
  simp
 rw[seed,probe,output,←Tangent.shift he' hc (C (C y)),map_pow]
 exact square ht (fun j=>lifted j (hp j))
  (rows (target hu (y_contact hp)) (restore hl (x_contact hp)) (restore hl (y_contact hp)))
end
end Koala73.Polar.ScaleBoard
end
end
/- ScaleBoardContent73 -/
section
set_option maxHeartbeats 290000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleBoard
open Polynomial Finset
open scoped Polynomial Classical
variable{F:Type*} [Field F]{m t:ℕ}{x y:F}{S:Finset F}
  {U:F[X]}{q:Polynomial (Polynomial (Polynomial F))}
theorem at_site(he:q.natDegree=m)(hm:0< m)(ht:t≤ m)
  (hx:x∈S)(hy:U.eval x=y)
  (hp:∀j,(Polynomial.X-C (C x))^(t-j)∣(taylor (C (C y)) q).coeff j):
  (Polynomial.X-C (C x))^(t^2)∣(board m S U q).content:=by
 have hl:Polynomial.X-C x∣nodes S:=dvd_prod_of_mem (fun i=>Polynomial.X-C i) hx
 have hu:Polynomial.X-C x∣C y-U:=by
  apply dvd_iff_isRoot.mpr
  rw[IsRoot.def,eval_sub,eval_C,hy,sub_self]
 have hl':=_root_.map_dvd (mapRingHom (C (R:=F))) hl
 have hu':=_root_.map_dvd (mapRingHom (C (R:=F))) hu
 rw[coe_mapRingHom,Polynomial.map_sub,map_X,map_C] at hl' hu'
 rw[Polynomial.map_sub,map_C] at hu'
 exact dvd_content_iff_C_dvd.mpr (local_charge he hm ht hl' hu' hp)
theorem coprime(h:x≠y):IsCoprime (Polynomial.X-C (C x)) (Polynomial.X-C (C y)):=by
 apply isCoprime_X_sub_C_of_isUnit_sub
 rw[←map_sub]
 exact(sub_ne_zero.mpr h).isUnit.map C
variable{ι:Type*}{T:Finset ι}{u v:ι→F}{w:ι→ℕ}
def divisor(T:Finset ι)(u:ι→F)(w:ι→ℕ):=
 ∏i∈T,(Polynomial.X-C (u i))^(w i^2)
theorem degree(T:Finset ι)(u:ι→F)(w:ι→ℕ):
  (divisor T u w).natDegree= ∑i∈T,w i^2:=by
 rw[divisor,natDegree_prod _ _ (fun _ _=>pow_ne_zero _ (X_sub_C_ne_zero _))]
 simp only[natDegree_pow,natDegree_X_sub_C,mul_one]
theorem product(he:q.natDegree=m)(hm:0< m)
  (hi:Set.InjOn u ↑T)(hx:∀i∈T,u i∈S)(hy:∀i∈T,U.eval (u i)=v i)
  (ht:∀i∈T,w i≤ m)
  (hp:∀i∈T, ∀j,(Polynomial.X-C (C (u i)))^(w i-j)∣(taylor (C (C (v i))) q).coeff j):
  (divisor T u w).map C∣(board m S U q).content:=by
 rw[divisor,←coe_mapRingHom,map_prod]
 simp only[coe_mapRingHom,Polynomial.map_pow,Polynomial.map_sub,map_X,map_C]
 apply prod_dvd_of_coprime
 · intro i hi₁ j hi₂ h
   exact(coprime (x:=u i) (y:=u j) (fun h'=>h (hi hi₁ hi₂ h'))).pow
 exact fun i h=>at_site he hm (ht i h) (hx i h) (hy i h) (hp i h)
theorem charge(he:q.natDegree=m)(hm:0< m)
  (hn:board m S U q≠0)
  (hi:Set.InjOn u ↑T)(hx:∀i∈T,u i∈S)(hy:∀i∈T,U.eval (u i)=v i)
  (ht:∀i∈T,w i≤ m)
  (hp:∀i∈T, ∀j,(Polynomial.X-C (C (u i)))^(w i-j)∣(taylor (C (C (v i))) q).coeff j):
  ∑i∈T,w i^2≤(board m S U q).content.natDegree:=by
 have hb:=natDegree_le_of_dvd (product he hm hi hx hy ht hp) (mt content_eq_zero_iff.mp hn)
 rwa[natDegree_map_eq_of_injective C_injective,degree] at hb
end Koala73.Polar.ScaleBoard
end
end
/- ScaleBoardBill73 -/
section
set_option maxHeartbeats 950000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleBoard
open Polynomial Finset
open scoped Polynomial Classical
open Koala73.Square
variable{F:Type*} [Field F]{m p d n E e H c M A:ℕ}{s S:Finset F}
  {P q:Polynomial (Polynomial (Polynomial F))}{U:F[X]}{f:F→F[X]}
theorem split_saving(hp:P≠0)(hx:∀i,(P.coeff i).natDegree≤e)
  (hs:c≤P.content.natDegree)(j:ℕ):(P.primPart.coeff j).natDegree≤e-c:=by
 by_cases hj:P.primPart.coeff j=0
 · simp[hj]
 have h:=congrArg (fun R:Polynomial (Polynomial (Polynomial F))=>R.coeff j)
  (eq_C_content_mul_primPart P)
 rw[coeff_C_mul] at h
 have hh:=hx j
 rw[h,natDegree_mul (mt content_eq_zero_iff.mp hp) hj] at hh
 omega
variable[Fintype F][CharP F p]
theorem bill(hc:ScaleCap F p M n E e d)(hn:S.card≤n)(hu:U.natDegree≤n)
  (ht:Instance S U f s A d)(hr:Rooted q s f)
  (he:q.natDegree=m)(hm:0< m)(hM:m≤M)
  (hx:Fit q E d)(hz:∀i,narrow (q.coeff i) H)
  (hy:resultant q (derivative q) m m≠0)(hb:resultant q (fleck q) m m≠0)
  (hi:Top q s f d)
  (hsave:board m S U q≠0→c≤(board m S U q).content.natDegree):
  s.card*(A-d)≤priceTag M (e-c) (A-d)*H:=by
 let P:=board m S U q
 let v:=fun z:F=>(cert q m).map (evalRingHom z)=0
 let a:=s.filter v
 let b:=s.filter fun z=> ¬v z
 have ha:a.card≤(4*M+1)*H:=
  ((cert_narrow hz).few (cert_ne he hm hy hb) s).trans
   (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hM) _))
 have hp:b.card*(A-d)≤2*(e-c)*(2*M*H):=by
  by_cases hv:b.Nonempty
  · obtain⟨z,hz'⟩:=hv
    have hz₀:(cert q m).map (evalRingHom z)≠0:=(mem_filter.mp hz').2
    obtain⟨hdeg,hsep,_⟩:=spec_deg he hm hz₀
    have hP:P≠0:=by
     have hw:specialize P z≠0:=by
      rw[show P=board m S U q from rfl,read_board,←seed_eq]
      exact seed_ne (U:=U) hdeg hm (nodes_ne S) hsep
     exact fun h=>hw (by rw[h,specialize,Polynomial.map_zero])
    have hPx (i:ℕ):(P.coeff i).natDegree≤e:=
     seed_graded (A:=Polynomial F) (n:=n) (m:=m) (P:=q) (E:=E) (e:=e) (d:=d) (l:=(nodes S).map C) (U:=U.map C) hx
      (natDegree_map_le.trans ((nodes_deg S).le.trans hn))
      (natDegree_map_le.trans hu) (scale_bridge hc.bound hc.expr hM) i
    have hPz (i:ℕ):narrow (P.coeff i) (2*M*H):=
     ((Size.deg F).lift.lift.up
      (seed_height (m:=m) (H:=H) (q:=q) (Size.deg F) (constant_height (nodes S)) (constant_height U) hz)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hM))) i
    obtain⟨hd,_,hz''⟩:=split_bounds hP hPx hPz
    have hx':=split_saving hP hPx (hsave hP)
    have hww:P.primPart.natDegree≤2*M:=by
     rw[natDegree_primPart]
     exact(seed_width (m:=m) (q:=q) (l:=(nodes S).map C) (U:=U.map C)).trans (Nat.mul_le_mul_left 2 hM)
    apply Koala73.Polar.total (isPrimitive_primPart P) hx' hz''
     ((Nat.mul_le_mul (Nat.sub_le e c) hww).trans_lt hc.large)
    intro w hw
    obtain⟨hw',hc'⟩:=mem_filter.mp hw
    obtain⟨T,hT,hA,ht'⟩:=ht.rich w hw'
    obtain⟨h₁,h₂⟩:=due (hM.trans_lt hc.fac) he hm hy
     (hd.trans_lt hc.characteristic) (show P=board m S U q from rfl) (z:=w) hc'
     hT ht' (hr w hw') (hi w hw' (by rwa[he]))
    exact⟨h₁,Nat.sub_le_iff_le_add.mpr (hA.trans h₂)⟩
  simp[not_nonempty_iff_eq_empty.mp hv]
 have hcard:a.card+b.card=s.card:=card_filter_add_card_filter_not ..
 rw[←hcard,add_mul,add_comm,priceTag,add_mul]
 exact Nat.add_le_add (by rwa[mul_assoc (2*(e-c))]) (by
  rw[mul_right_comm]
  exact Nat.mul_le_mul_right _ ha)
end Koala73.Polar.ScaleBoard
end
end
/- ScaleAssignOrd73 -/
section
set_option maxRecDepth 16000
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleProfile
open Polynomial Finset
open scoped Polynomial Classical
variable{A:Type*} [CommRing A][IsDomain A]{π y:A}{P Q:Polynomial A}{u m:ℕ}
def ord(π y:A)(u:ℕ)(P:Polynomial A):=
 multiplicity (C π) ((taylor y P).comp (C (π^u)*Polynomial.X))
theorem ord_nonzero(hp:Prime π)(hP:P≠0):
  (taylor y P).comp (C (π^u)*Polynomial.X)≠0:=by
 rwa[Ne,comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero
  (pow_ne_zero u hp.ne_zero)),taylor_eq_zero]
theorem ord_mul[UniqueFactorizationMonoid A](hp:Prime π)(hP:P≠0)(hQ:Q≠0):
  ord π y u (P*Q)= ord π y u P+ord π y u Q:=by
 have h:Prime (C π):=prime_C_iff.mpr hp
 rw[ord,taylor_mul,mul_comp]
 exact multiplicity_mul h (FiniteMultiplicity.of_prime_left h
  (mul_ne_zero (ord_nonzero hp hP) (ord_nonzero hp hQ)))
theorem ord_coeff(hp:Prime π)(j:ℕ):
  π^(ord π y u P-j*u)∣(taylor y P).coeff j:=by
 have hh:(C π)^ord π y u P∣(taylor y P).comp (C (π^u)*Polynomial.X):=
  pow_multiplicity_dvd _ _
 rw[←map_pow] at hh
 have ht:=(C_dvd_iff_dvd_coeff _ _).mp hh j
 rw[comp_C_mul_X_coeff,←pow_mul,mul_comm u j] at ht
 by_cases hj:j*u≤ord π y u P
 · apply(mul_dvd_mul_iff_right (pow_ne_zero (j*u) hp.ne_zero)).mp
   rwa[←pow_add,Nat.sub_add_cancel hj]
 rw[Nat.sub_eq_zero_of_le (by omega),pow_zero]
 exact one_dvd _
theorem le_ord[UniqueFactorizationMonoid A](hp:Prime π)(hP:P≠0)
  (hv:∀j,π^(m-j*u)∣(taylor y P).coeff j):m≤ord π y u P:=by
 have h:Prime (C π):=prime_C_iff.mpr hp
 apply(FiniteMultiplicity.of_prime_left h (ord_nonzero (y:=y) (u:=u) hp hP)).le_multiplicity_of_pow_dvd
 rw[←map_pow,C_dvd_iff_dvd_coeff]
 intro j
 rw[comp_C_mul_X_coeff,←pow_mul,mul_comm u j]
 apply dvd_trans (pow_dvd_pow π (show m≤ m-j*u+j*u by omega))
 rw[pow_add]
 exact mul_dvd_mul (hv j) (dvd_refl _)
theorem ord_lead(hp:Prime π):
  π^(ord π y u P-P.natDegree*u)∣P.leadingCoeff:=by
 have h:=ord_coeff (P:=P) (y:=y) (u:=u) hp (taylor y P).natDegree
 rwa[coeff_natDegree,natDegree_taylor,leadingCoeff_taylor] at h
theorem ord_le(hp:Prime π)(hP:P.IsPrimitive):
  ord π y u P≤P.natDegree*u:=by
 by_contra! ht
 have hh:C π∣taylor y P:=by
  apply(C_dvd_iff_dvd_coeff _ _).mpr
  intro j
  by_cases hj:j≤P.natDegree
  · have hl:=Nat.mul_le_mul_right u hj
    exact dvd_trans (dvd_pow_self π (show ord π y u P-j*u≠0 by omega)) (ord_coeff hp j)
  rw[coeff_eq_zero_of_natDegree_lt (by rw[natDegree_taylor];omega)]
  exact dvd_zero _
 obtain⟨G,hG⟩:=hh
 have hc:=congrArg (taylor (-y)) hG
 rw[taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_C] at hc
 exact hp.not_isUnit (hP π ⟨_,hc⟩)
end Koala73.Polar.ScaleProfile
end
end
/- ScaleBoardOrd73 -/
section
set_option maxHeartbeats 950000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleBoard
open Polynomial Finset
open scoped Polynomial Classical
open ScaleProfile
open Koala73.Square
variable{F:Type*} [Field F]{m p d n E e H M A:ℕ}{s S:Finset F}
  {q:Polynomial (Polynomial (Polynomial F))}{U:F[X]}{f:F→F[X]}
variable{ι:Type*}{T:Finset ι}{u v:ι→F}
def contact(q:Polynomial (Polynomial (Polynomial F)))(x y:F):=
 ord (Polynomial.X-C (C x)) (C (C y)) 1 q
variable[Fintype F][CharP F p]
end Koala73.Polar.ScaleBoard
end
end
section
set_option maxHeartbeats 1100000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleBoard
open Polynomial Finset Koala73.Square
open scoped Polynomial Classical
variable{F:Type*} [Field F]
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable{M n E e p A d H k m h j W B L:ℕ}
variable{S s:Finset F}{U:F[X]}{f:F→F[X]}{q b r:Polynomial (Polynomial (Polynomial F))}
/- FairSum71 -/
section
def Fee(A d B L:ℕ)(S:Finset F)(U:F[X])(q:Aj):Prop:=
 ∀{s:Finset F} {f:F→F[X]},Instance S U f s A d→Rooted q s f→s.card≤L →
  s.card*(A-d)≤B*highZ q+q.natDegree*(A-d)
theorem fee_const(hm:q.natDegree=0)(hn:q≠0)(hp:A-d≤B):Fee A d B L S U q:=by
 intro s f ht hr _
 apply(Nat.mul_le_mul_right _ (constant_label hn hm hr)).trans
 rw[mul_comm]
 exact(Nat.mul_le_mul_right _ hp).trans (Nat.le_add_right _ _)
theorem fee_fixed(hm:highZ q=0)(hn:q≠0):Fee A d B L S U q:=by
 intro s f ht hr _
 exact(Nat.mul_le_mul_right _ (fixed_label hn hm ht hr)).trans (Nat.le_add_left _ _)
theorem fee_mul(hb:Fee A d B L S U b)(hq:Fee A d B L S U q)
  (hn:b*q≠0):Fee A d B L S U (b*q):=by
 intro s f ht hr hL
 obtain⟨hb',hq'⟩:=mul_ne_zero_iff.mp hn
 let P₁:=fun z=>(specialize b z).eval (f z)=0
 let a:=s.filter P₁
 let v:=s.filter fun z=> ¬P₁ z
 have ha:a⊆s:=filter_subset _ _
 have hv:v⊆s:=filter_subset _ _
 have h₁:Rooted b a f:=fun z hz=>(mem_filter.mp hz).2
 have h₂:Rooted q v f:=by
  intro z hz
  have h:=hr z (hv hz)
  rw[specialize,Polynomial.map_mul,eval_mul] at h
  exact(mul_eq_zero.mp h).resolve_left (mem_filter.mp hz).2
 have hx:=hb (ht.subset ha) h₁ ((card_le_card ha).trans hL)
 have hy:=hq (ht.subset hv) h₂ ((card_le_card hv).trans hL)
 have hs:a.card+v.card=s.card:=card_filter_add_card_filter_not ..
 rw[←hs,add_mul,highZ_mul hb' hq',mul_add,natDegree_mul hb' hq',add_mul]
 omega
theorem fee_all(hp:A-d≤B)(hn:q≠0)
  (h:∀b:Aj,b∣q→Irreducible b→0<b.natDegree→0<highZ b →
   Fee A d B L S U b):Fee A d B L S U q:=by
 induction q using WfDvdMonoid.induction_on_irreducible with
 | zero=>exact False.elim (hn rfl)
 | unit u hu=>
  obtain⟨x,_,rfl⟩:=Polynomial.isUnit_iff.mp hu
  exact fee_const (natDegree_C _) hn hp
 | mul a i ha hi ih=>
  have hi':Fee A d B L S U i:=by
   by_cases hy:i.natDegree=0
   · exact fee_const hy hi.ne_zero hp
   by_cases hz:highZ i=0
   · exact fee_fixed hz hi.ne_zero
   exact h i (dvd_mul_right _ _) hi (Nat.pos_of_ne_zero hy) (Nat.pos_of_ne_zero hz)
  intro s f ht hr hL
  exact fee_mul hi' (ih ha fun b hb=>h b (hb.trans (dvd_mul_left a i))) hn ht hr hL
end
/- FairPull71 -/
/- Frobenius pullback saves a factor p in the label degree. Adapted from ScalePrice73. -/
section
def tollRate(M B g:ℕ):=4*B+(4*M+1)*g
theorem price_small(hk:k≤M)(hb:k*e≤B):
  priceTag k e h≤tollRate M B h:=by
 rw[priceTag,tollRate,show 2*e*(2*k)=4*(k*e) by ring]
 exact Nat.add_le_add (Nat.mul_le_mul_left _ hb)
  (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hk) _))
theorem flat_rate(h₁:M*e≤p*B)(h₂:p*k≤H)(h₃:k≤H):
  priceTag M e h*k≤tollRate M B h*H:=by
 unfold priceTag tollRate
 rw[Nat.add_mul _ _ k,Nat.add_mul _ _ H]
 apply Nat.add_le_add _ (Nat.mul_le_mul_left _ h₃)
 calc
  _=4*(M*e)*k:=by ring
  _≤4*(p*B)*k:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 h₁)
  _=4*B*(p*k):=by ring
  _≤_:=Nat.mul_le_mul_left _ h₂
variable[Fintype F][CharP F p][Fact p.Prime]
theorem fee_fleck(hc:ScaleCap F p M n E e d)(hn:S.card≤n)
  (hs:n+4*M*E+L*E<Fintype.card F)(hq:M*e≤p*B)
  (hne:q≠0)(hM:q.natDegree≤M)(hw:Fit q E d)
  (hz:0<highZ q)(hflat:fleck q=0):
  Fee A d (tollRate M B (A-d)) L S U q:=by
 intro t g ht hr hL
 have hp:p.Prime:=Fact.out
 obtain⟨b,hb⟩:=pull_back hflat hp.ne_zero
 have hh:highZ b*p≤highZ q:=by
  apply(Nat.le_div_iff_mul_le hp.pos).mp
  apply highZ_le.mpr
  intro i j
  apply(Nat.le_div_iff_mul_le hp.pos).mpr
  have hv:=highZ_le.mp (le_refl (highZ q)) i j
  conv at hv=>lhs;rw[←hb,coeff_map,coe_mapRingHom,coeff_map]
  exact(natDegree_expand p ((b.coeff i).coeff j)).ge.trans hv
 obtain⟨hwb,hdb⟩:=pull_fit hb hp.pos hw
 have hnb:b≠0:=by
  intro h
  rw[h,Polynomial.map_zero] at hb
  exact hne hb.symm
 let u:=frobenius F p
 have hi:Function.Injective u:=frobenius_inj F p
 have htu:=ht.relabel u hi
 have hrt:Rooted b (t.image u) (g ∘ Function.invFun u):=by
  intro z hzt
  obtain⟨x,hx,rfl⟩:=mem_image.mp hzt
  rw[Function.comp_apply,Function.leftInverse_invFun hi]
  change eval (g x) (specialize b (x^p))=0
  rw[pull_eval hb]
  exact hr x hx
 have hcard:n+4*M*E+(t.image u).card*E<Fintype.card F:=by
  rw[card_image_of_injective _ hi]
  exact(Nat.add_le_add_left (Nat.mul_le_mul_right E hL) _).trans_lt hs
 have hu:=scale_cost hc hn (le_refl (highZ b)) hnb (hdb.le.trans hM) hwb htu hrt hcard
 rw[card_image_of_injective _ hi,hdb] at hu
 rw[mul_comm] at hh
 exact hu.trans (Nat.add_le_add_right (flat_rate hq hh (pull_cost hb hp.one_lt hz).le) _)
end
end Koala73.Polar.ScaleBoard
end
end
section
set_option maxHeartbeats 950000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleBoard
/- OrbitMove71 -/
section
open Polynomial Finset ScaleProfile
open scoped Polynomial Classical
section
variable{A:Type*} [CommRing A]
  {E d:ℕ}{q:Polynomial (Polynomial A)}{c:A}
theorem fit_hasse(hf:Fit q E d)(j:ℕ):
  Fit (hasseDeriv j q) (E-j*d) d:=by
 intro i hi
 rw[hasseDeriv_coeff] at hi ⊢
 have h:=hf (i+j) (right_ne_zero_of_mul hi)
 rw[Nat.add_mul] at h
 rw[←C_eq_natCast]
 exact(Nat.add_le_add_right (natDegree_C_mul_le ..) _).trans (by omega)
theorem shift_hasse(j:ℕ):
  hasseDeriv j (shift E d c q)=shift (E-j*d) d c (hasseDeriv j q):=by
 ext i:2
 rw[hasseDeriv_coeff,coeff_shift,coeff_shift,hasseDeriv_coeff,Nat.add_mul,
  Nat.sub_sub,add_comm (i*d),←C_eq_natCast,warp_const]
theorem shift_taylor(hf:Fit q E d)(j:ℕ){g:A[X]}(hg:g.natDegree≤d):
  (taylor (warp d c g) (shift E d c q)).coeff j =
   warp (E-j*d) c ((taylor g q).coeff j):=by
 rw[taylor_coeff,taylor_coeff,shift_hasse,(fit_hasse hf j).eval_shift hg]
end
section
variable{A:Type*} [CommRing A][IsDomain A]{π y z:A}
  {P:Polynomial A}{m:ℕ}
theorem change_ord[UniqueFactorizationMonoid A](hp:Prime π)(hn:P≠0)
  (hz:π∣z-y):ord π y 1 P≤ord π z 1 P:=by
 obtain⟨r,hr⟩:=hz
 have he:(taylor z P).comp (C (π^1)*Polynomial.X) =
   taylor r ((taylor y P).comp (C (π^1)*Polynomial.X)):=by
  rw[sub_eq_iff_eq_add.mp hr]
  simp only[taylor_apply,comp_assoc,add_comp,X_comp,C_comp,mul_comp,map_add,map_mul,
   pow_one,mul_add,add_assoc]
 have hb:C π^ord π y 1 P∣(taylor y P).comp (C (π^1)*Polynomial.X):=
  pow_multiplicity_dvd _ _
 have h:Prime (C π):=prime_C_iff.mpr hp
 apply(FiniteMultiplicity.of_prime_left h
  (ord_nonzero (y:=z) (u:=1) hp hn)).le_multiplicity_of_pow_dvd
 rw[he]
 obtain⟨T,hT⟩:=hb
 rw[hT,taylor_mul,taylor_pow,taylor_C]
 exact dvd_mul_right _ _
theorem warp_power_dvd{E:ℕ}{f:A[X]}{x c:A}
  (hf:f.natDegree≤E)(hd:(Polynomial.X-C x)^m∣f)
  {π':A[X]}(hw:π'∣warp 1 c (Polynomial.X-C x)):
  π'^m∣warp E c f:=by
 by_cases hn:f=0
 · rw[hn,warp_zero]
   exact dvd_zero _
 obtain⟨g,hg⟩:=hd
 rw[hg,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _))
  (right_ne_zero_of_mul (hg ▸ hn)),natDegree_pow,natDegree_X_sub_C] at hf
 have hh:=warp_mul (c:=c) (f:=(Polynomial.X-C x)^m) (E:=m*1)
  (by rw[natDegree_pow,natDegree_X_sub_C]) (show g.natDegree≤E-m from by omega)
 rw[mul_one,Nat.add_sub_of_le (show m≤E by omega)] at hh
 have h₀:=warp_pow (c:=c) (show(Polynomial.X-C x).natDegree≤1 from (natDegree_X_sub_C _).le) m
 rw[mul_one] at h₀
 rw[hg,hh,h₀]
 exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hw m) _
end
section
variable{F:Type*} [Field F]{q:Polynomial (Polynomial (Polynomial F))}
  {E d:ℕ}{x y c:F}
theorem moved_value(hx:x≠c){p:F[X]}(hp:p.natDegree≤d):
  eval (C ((x-c)⁻¹)) (warp d (C c) (p.map C))=C (p.eval x/(x-c)^d):=by
 have hv:(warp d c p).eval ((x-c)⁻¹)=p.eval x/(x-c)^d:=
  (eq_div_iff (pow_ne_zero d (sub_ne_zero.mpr hx))).mpr (warp_at hp hx)
 rw[←warp_map,eval_map_apply,hv]
theorem contact_shift(hx:x≠c)(hf:Fit q E d)(hq:q≠0):
  contact q x y≤contact (shift E d (C c) q) ((x-c)⁻¹) (y/(x-c)^d):=by
 have hn:shift E d (C c) q≠0:=by
  intro hz
  apply hq
  apply support_eq_empty.mp
  rw[←shift_support (E:=E) (d:=d) (c:=C c),hz,support_zero]
 have hp:=prime_X_sub_C (C ((x-c)⁻¹))
 have hb:Polynomial.X-C (C ((x-c)⁻¹)) ∣
   (C (C (y/(x-c)^d))-warp d (C c) (C (C y))):=by
  have ha:=moved_value hx (show(C y).natDegree≤d by simp)
  rw[map_C,eval_C] at ha
  rw[dvd_iff_isRoot,IsRoot.def,eval_sub,eval_C,ha,sub_self]
 have ht:Polynomial.X-C (C ((x-c)⁻¹)) ∣
   warp 1 (C c) (Polynomial.X-C (C x)):=by
  have ha:=moved_value hx (show(Polynomial.X-C x).natDegree≤1 from
   (natDegree_X_sub_C _).le)
  rw[Polynomial.map_sub,Polynomial.map_X,map_C,eval_sub,eval_X,eval_C,sub_self,
   zero_div,map_zero] at ha
  rwa[dvd_iff_isRoot,IsRoot.def]
 refine le_trans ?_ (change_ord hp hn hb)
 apply le_ord hp hn
 intro j
 have hg:(C (C y)).natDegree≤d:=by simp
 rw[shift_taylor hf j hg]
 apply warp_power_dvd _ _ ht
 · rw[taylor_coeff]
   exact(fit_hasse hf j).eval_le hg
 exact ord_coeff (prime_X_sub_C (C x)) j
end
end
/- OrbitFlat71 -/
section
open Polynomial Finset Module ScaleProfile Koala73.Square
open scoped Polynomial Classical
variable{F:Type*} [Field F]{m p d n E e H M A:ℕ}{s S:Finset F}
  {q:Polynomial (Polynomial (Polynomial F))}{U:F[X]}{f:F→F[X]}{c:F}
theorem move_exact(h:Instance S U f s A d)(hc:c∉S):
  ∃S':Finset F, ∃U':F[X],S'.card=S.card∧U'.natDegree≤S.card ∧
   (∀x∈S,(x-c)⁻¹∈S')∧(∀x∈S,U'.eval ((x-c)⁻¹)=U.eval x/(x-c)^d) ∧
   Instance S' U' (fun z=>warp d c (f z)) s A d:=by
 let x:=fun t:F=>(t-c)⁻¹
 have hi:Function.Injective x:=by
  intro u v huv
  exact sub_left_inj.mp (inv_injective huv)
 let w:=fun t=>U.eval t/(t-c)^d
 let u:=Lagrange.interpolate S x w
 have hu (t:F) (ht:t∈S):u.eval (x t)=w t:=
  Lagrange.eval_interpolate_at_node w hi.injOn ht
 refine⟨S.image x,u,card_image_of_injective _ hi,?_,fun _ ht=>mem_image_of_mem x ht,
  hu,?_,fun z hz=>warp_deg (h.deg z hz),?_⟩
 · by_cases he:u=0
   · simp[he]
   exact((natDegree_lt_iff_degree_lt he).mpr (Lagrange.degree_interpolate_lt w hi.injOn)).le
 · intro z hz y hy he
   exact h.diff hz hy (warp_inj _ _ he)
 intro z hz
 obtain⟨T,hT,ht,ha⟩:=h.rich z hz
 refine⟨T.image x,image_mono x hT,by rwa[card_image_of_injective _ hi],?_⟩
 intro a ha'
 obtain⟨t,h₁,rfl⟩:=mem_image.mp ha'
 have htc:t≠c:=by intro he;exact hc (he ▸ hT h₁)
 rw[hu _ (hT h₁)]
 apply(eq_div_iff (pow_ne_zero d (sub_ne_zero.mpr htc))).mpr
 exact(warp_at (h.deg z hz) htc).trans (ha t h₁)
theorem charge_move{S':Finset F}{U':F[X]}
  (hc:c∉S)(he:q.natDegree=m)(hm:0< m)
  (hx:Fit q E d)(hprim:q.IsPrimitive)
  (hs:∀x∈S,(x-c)⁻¹∈S')(hu:∀x∈S,U'.eval ((x-c)⁻¹)=U.eval x/(x-c)^d)
  (hn:board m S' U' (shift E d (C c) q)≠0):
  ∑x∈S,contact q x (U.eval x)^2 ≤
   (board m S' U' (shift E d (C c) q)).content.natDegree:=by
 have hq:q≠0:=by
  intro h
  rw[h,natDegree_zero] at he
  exact hm.ne he
 have hi:Function.Injective (fun x:F=>(x-c)⁻¹):=by
  intro x y h
  exact sub_left_inj.mp (inv_injective h)
 refine charge (w:=fun x=>contact q x (U.eval x)) (shift_deg.trans he) hm hn
  hi.injOn hs hu ?_ ?_
 · intro x _
   simpa only[contact,he,mul_one] using
    ord_le (y:=C (C (U.eval x))) (u:=1) (prime_X_sub_C (C x)) hprim
 intro x h j
 have hs':=contact_shift (y:=U.eval x) (show x≠c by intro hh;exact hc (hh ▸ h)) hx hq
 apply dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_right hs' j))
 simpa only[contact,mul_one] using
  ord_coeff (P:=shift E d (C c) q) (u:=1) (y:=C (C (U.eval x/(x-c)^d)))
   (prime_X_sub_C (C ((x-c)⁻¹))) j
variable[Fintype F][CharP F p]
theorem contact_flat(hc:ScaleCap F p M n E e d)(hn:S.card≤n)
  (ht:Instance S U f s A d)(hr:Rooted q s f)
  (he:q.natDegree=m)(hm:0< m)(hM:m≤M)
  (hx:Fit q E d)(hz:∀i,narrow (q.coeff i) H)
  (hy:resultant q (derivative q) m m≠0)(hb:resultant q (fleck q) m m≠0)
  (hcard:n+4*M*E+s.card*E<Fintype.card F)(hprim:q.IsPrimitive):
  s.card*(A-d)≤priceTag M (e - ∑x∈S,contact q x (U.eval x)^2) (A-d)*H:=by
 let t:=resultant q (derivative q) m m*resultant q (fleck q) m m
 have ht':t.natDegree≤4*M*E:=by
  let v:=Size.deg F[X]
  have hq:v.lift.ok q E:=hx.limit
  have h₁:=v.res m m hq (v.der_ok hq)
  have h₂:=v.res m m hq (show v.lift.ok (fleck q) E from hx.fleck_ok.limit)
  apply le_trans (v.mul h₁ h₂)
  rw[show m*E+m*E+(m*E+m*E)=4*m*E by ring]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hM)
 have hw (z:F) (hz:z∈s):(slope q f z).natDegree≤E:=by
  have hk:Fit (specialize q z) E d:=hx.mapping (evalRingHom z)
  exact(hk.dy.eval_le (ht.deg z hz)).trans (Nat.sub_le _ _)
 obtain⟨c,hcs,hc₁,hc₂⟩:=choose_point t (s:=s) (slope q f) (mul_ne_zero hy hb)
  ht' hw (S:=S) (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn _) _) hcard)
 obtain⟨S',U',hS',hU',hs',hu',htm⟩:=move_exact ht hcs
 have hp:(speed F) (C c)=0:=by rw[speed_eq,derivative_C]
 have hv:=hx.shifting (C c)
 have hz':∀i,narrow ((shift E d (C c) q).coeff i) H:=
  (Size.deg F).shift_ok (q:=q) (E:=E) (d:=d) (c:=C c) (natDegree_C _).le hz
 dsimp only[t] at hc₁
 rw[eval_mul] at hc₁
 refine ScaleBoard.bill hc (hS'.le.trans hn) (hU'.trans hn) htm (hr.move hx ht.deg c)
  (shift_deg.trans he) hm hM hv hz' ?_ ?_
  (make_top hx (hm.trans_eq he.symm) hr ht.deg hc₂) (charge_move hcs he hm hx hprim hs' hu')
 · intro h
   apply(left_ne_zero_of_mul hc₁)
   rw[←shift_sep (c:=C c) hx,h,eval_zero]
 intro h
 apply(right_ne_zero_of_mul hc₁)
 rw[fleck,←shift_check hx hp]
 rw[fleck] at h
 rw[h,eval_zero]
end
end Koala73.Polar.ScaleBoard
end
end
section
set_option maxRecDepth 16000
section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleProfile
open Polynomial Finset
open scoped Polynomial Classical
/- ScaleAssignMass73 -/
section
variable{F:Type*} [Field F]{ι κ:Type*}{S T:Finset ι}{J:Finset κ}
variable{x r:ι→F}{π y:κ→F[X]}{u:κ→ℕ}{P Q:(F[X])[X]}
variable{f g:F[X]}{m b d M:ℕ}
local notation "τ" => (Polynomial.X : F[X])
structure Separate(S:Finset ι) (x:ι→F) (J:Finset κ) (π:κ→F[X]):Prop where
 inj:Set.InjOn x S
 prime:∀i∈J,Prime (π i)
 pair:∀i∈J, ∀j∈J,i≠j→IsCoprime (π i) (π j)
 cross:∀i∈S, ∀j∈J,IsCoprime (τ-C (x i)) (π j)
theorem Separate.degree(h:Separate S x J π){t:ι→ℕ}{p:κ→ℕ}
  (hg:g≠0)(hs:∀i∈S,(τ-C (x i))^(t i)∣g)
  (hp:∀j∈J,(π j)^(p j)∣g):
  (∑i∈S,t i) + ∑j∈J,(π j).natDegree*p j≤g.natDegree:=by
 have hc:IsCoprime (∏i∈S,(τ-C (x i))^(t i)) (∏j∈J,(π j)^(p j)):=
  IsCoprime.prod_left fun i hi=>IsCoprime.prod_right fun j hj=>(h.cross i hi j hj).pow
 have hx:(∏i∈S,(τ-C (x i))^(t i))∣g:=by
  refine Finset.prod_dvd_of_coprime ?_ hs
  intro i hi k hk hne
  have hij:x i≠x k:=fun he=>hne (h.inj hi hk he)
  exact(isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hij).isUnit).pow
 have hy:(∏j∈J,(π j)^(p j))∣g:=
  Finset.prod_dvd_of_coprime (fun i hi j hj hn=>(h.pair i hi j hj hn).pow) hp
 have hu:=natDegree_le_of_dvd (hc.mul_dvd hx hy) hg
 have hs' (i) (_:i∈S):=pow_ne_zero (t i) (X_sub_C_ne_zero (x i))
 have hp' (j) (hj:j∈J):=pow_ne_zero (p j) (h.prime j hj).ne_zero
 rw[natDegree_mul (prod_ne_zero_iff.mpr hs') (prod_ne_zero_iff.mpr hp'),
  natDegree_prod _ _ hs',natDegree_prod _ _ hp'] at hu
 simpa only[natDegree_pow,natDegree_X_sub_C,mul_one,mul_comm] using hu
end
/- ScaleAssignBend73 -/
section
variable{A:Type*} [CommRing A]{D α β:A}{P Q:A[X]}{u:ℕ}
def adjust(α:A)(P:A[X]):=
 ∑j∈P.support,C (P.coeff j*α^(P.natDegree-j))*Polynomial.X^j
theorem adjust_coeff(α:A)(P:A[X])(j:ℕ):
  (adjust α P).coeff j=P.coeff j*α^(P.natDegree-j):=by
 rw[adjust,finsetSum_coeff,sum_eq_single j]
 · rw[coeff_C_mul_X_pow,ite_eq_left rfl]
 · intro i _ hi
   rw[coeff_C_mul_X_pow,ite_eq_right (Ne.symm hi)]
 intro hj
 rw[notMem_support_iff.mp hj,zero_mul,map_zero,zero_mul,coeff_zero]
theorem adjust_degree(α:A)(P:A[X]):(adjust α P).natDegree=P.natDegree:=by
 apply le_antisymm
 · rw[natDegree_le_iff_coeff_eq_zero]
   intro j hj
   rw[adjust_coeff,coeff_eq_zero_of_natDegree_lt hj,zero_mul]
 by_cases hP:P=0
 · rw[hP,natDegree_zero]
   exact Nat.zero_le _
 apply le_natDegree_of_ne_zero
 rw[adjust_coeff,tsub_self,pow_zero,mul_one,coeff_natDegree]
 exact leadingCoeff_ne_zero.mpr hP
theorem adjust_lead(α:A)(P:A[X]):(adjust α P).leadingCoeff=P.leadingCoeff:=by
 rw[←coeff_natDegree,adjust_degree,adjust_coeff,tsub_self,pow_zero,mul_one,coeff_natDegree]
theorem adjust_ne(α:A)(hP:P≠0):adjust α P≠0:=
 leadingCoeff_ne_zero.mp (by rw[adjust_lead];exact leadingCoeff_ne_zero.mpr hP)
theorem adjust_comp(α:A)(P:A[X]):
  (adjust α P).comp (C α*Polynomial.X)=C (α^P.natDegree)*P:=by
 ext i
 rw[comp_C_mul_X_coeff,adjust_coeff,coeff_C_mul]
 by_cases hi:i≤P.natDegree
 · rw[mul_assoc,←pow_add,Nat.sub_add_cancel hi,mul_comm]
 rw[coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hi),zero_mul,zero_mul,mul_zero]
variable[IsDomain A]
theorem adjust_mul(hα:α≠0)(hP:P≠0)(hQ:Q≠0):
  adjust α (P*Q)=adjust α P*adjust α Q:=by
 apply sub_eq_zero.mp
 apply(comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero hα)).mp
 rw[sub_comp,mul_comp,adjust_comp,adjust_comp,adjust_comp,natDegree_mul hP hQ,pow_add,map_mul]
 ring
end
section
variable{F:Type*} [Field F]{ι κ:Type*}{S T:Finset ι}{J:Finset κ}
variable{x r:ι→F}{π:κ→F[X]}{α β:κ→(F[X])[X]}{u:κ→ℕ}
variable{P Q:Polynomial (Polynomial (Polynomial F))}{z:F}
variable{f g:F[X]}{m b d M:ℕ}
local notation "τ" => (Polynomial.X : F[X])
local notation "ξ" => (Polynomial.X : (F[X])[X])
local notation "Bi" => Polynomial (Polynomial F)
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
/- ScaleAssignLift73 -/
section
def grade(d:ℕ)(P:Tri):=(Bivariate.swap (Polar.scaled d P)).natDegree
theorem grade_fit(d:ℕ)(P:Tri):Fit P (grade d P) d:=weight_iff.mpr le_rfl
theorem grade_mul(hp:P≠0)(hq:Q≠0):
  grade d (P*Q)=grade d P+grade d Q:=by
 rw[grade,Polar.scaled,mul_comp,map_mul]
 exact natDegree_mul
  ((map_ne_zero_iff Bivariate.swap Bivariate.swap.injective).mpr (Polar.scaled_ne hp))
  ((map_ne_zero_iff Bivariate.swap Bivariate.swap.injective).mpr (Polar.scaled_ne hq))
theorem lift_prime(hp:Prime g):Prime (g.map C):=by
 rw[←MulEquiv.prime_iff Bivariate.swap,Bivariate.swap_map_C,prime_C_iff]
 exact hp
theorem lift_column{G:Bi}{p:ℕ}(hd:(g.map C)^p∣G)(i:ℕ):
  g^p∣(Bivariate.swap G).coeff i:=by
 have hh:=_root_.map_dvd Bivariate.swap hd
 rw[map_pow,Bivariate.swap_map_C,←map_pow] at hh
 exact(C_dvd_iff_dvd_coeff _ _).mp hh i
theorem Separate.lift_degree(h:Separate S x J π){t:ι→ℕ}{p:κ→ℕ}{G:Bi}
  (hg:G≠0)(hs:∀i∈S,(ξ-C (C (x i)))^(t i)∣G)
  (hp:∀j∈J,((π j).map C)^(p j)∣G):
  (∑i∈S,t i) + ∑j∈J,(π j).natDegree*p j≤G.natDegree:=by
 let a:=(Bivariate.swap G).natDegree
 have hn:(Bivariate.swap G).coeff a≠0:=by
  rw[show a=_ from rfl,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr ((map_ne_zero_iff _ Bivariate.swap.injective).mpr hg)
 have hh:((Bivariate.swap G).coeff a).natDegree≤G.natDegree:=by
  apply(axis_bound (q:=Bivariate.swap G)).mp
  exact le_of_eq (congrArg natDegree (Bivariate.swap.symm_apply_apply G))
 apply le_trans _ hh
 refine h.degree hn ?_ (fun j hj=>lift_column (hp j hj) a)
 intro i hi
 apply lift_column
 rw[Polynomial.map_sub,map_X,map_C]
 exact hs i hi
def siteValue(x r:ι→F)(P:Tri)(i:ι):=
 ord (ξ-C (C (x i))) (C (C (r i))) 1 P
def contactMass(J:Finset κ)(π:κ→F[X])(α β:κ→Bi)(u:κ→ℕ)(P:Tri):=
 ∑i∈J,(π i).natDegree*ord ((π i).map C) (β i) (u i) (adjust (α i) P)
end
/- ScaleAssignLead73 -/
section
theorem contactMass_mul(hp:∀j∈J,Prime (π j))
  (ha:∀j∈J, ¬ (π j).map C∣α j)(hP:P≠0)(hQ:Q≠0):
  contactMass J π α β u (P*Q)=contactMass J π α β u P+contactMass J π α β u Q:=by
 rw[contactMass,contactMass,contactMass,←sum_add_distrib]
 apply sum_congr rfl
 intro j hj
 have hx:α j≠0:=by
  intro hz
  apply ha j hj
  rw[hz]
  exact dvd_zero _
 rw[adjust_mul hx hP hQ,ord_mul (lift_prime (hp j hj)) (adjust_ne _ hP) (adjust_ne _ hQ),
  Nat.mul_add]
theorem contactMass_ge(hp:∀j∈J,Prime (π j))(hn:Q≠0)
  (hc:∀j∈J, ∀i,(π j).map C^(M*u j-i*u j) ∣
   (taylor (β j) (adjust (α j) Q)).coeff i):
  (∑j∈J,(π j).natDegree*u j)*M≤contactMass J π α β u Q:=by
 rw[contactMass,sum_mul]
 apply sum_le_sum
 intro j hj
 rw[mul_assoc,mul_comm (u j)]
 exact Nat.mul_le_mul_left _ (le_ord (lift_prime (hp j hj)) (adjust_ne _ hn) (hc j hj))
theorem Separate.lift_cost(h:Separate S x J π)
  (hπ:(∑j∈J,(π j).natDegree*u j)=2*b)(hP:P≠0):
  contactMass J π α β u P+P.natDegree*d+(∑i∈S,(siteValue x r P i-P.natDegree)) ≤
   grade (d+2*b) P:=by
 let p:=fun j=>ord ((π j).map C) (β j) (u j) (adjust (α j) P)-P.natDegree*u j
 have hl:(∑i∈S,(siteValue x r P i-P.natDegree)) +
   (∑j∈J,(π j).natDegree*p j)≤P.leadingCoeff.natDegree:=by
  apply h.lift_degree (leadingCoeff_ne_zero.mpr hP)
  · intro i _
    simpa only[siteValue,mul_one] using
     ord_lead (π:=ξ-C (C (x i))) (y:=C (C (r i))) (P:=P) (u:=1) (prime_X_sub_C _)
  intro j hj
  simpa only[adjust_lead,adjust_degree,p] using ord_lead (P:=adjust (α j) P)
   (y:=β j) (u:=u j) (lift_prime (h.prime j hj))
 have hp:contactMass J π α β u P≤(∑j∈J,(π j).natDegree*p j)+P.natDegree*(2*b):=by
  rw[←hπ,mul_sum,contactMass,←sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw[mul_left_comm P.natDegree,←mul_add]
  exact Nat.mul_le_mul_left _ (by unfold p;omega)
 have hw:=grade_fit (d+2*b) P P.natDegree
  (by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr hP)
 rw[coeff_natDegree,mul_add] at hw
 omega
end
/- ScaleAssignRead73 -/
section
theorem ord_image{A B:Type*} [CommRing A][IsDomain A][CommRing B]
  (φ:A →+* B){D y:A}(G:A[X]){n:ℕ}{c:B}
  (hh:φ D^n∣c-φ y):φ D^(ord D y n G)∣(G.map φ).eval c:=by
 obtain⟨L,hL⟩:=hh
 have ht:C D^ord D y n G∣(taylor y G).comp (C (D^n)*Polynomial.X):=
  pow_multiplicity_dvd _ _
 have he:=_root_.map_dvd (mapRingHom φ) ht
 simp only[coe_mapRingHom,Polynomial.map_pow,map_C,Polynomial.map_comp,Polynomial.map_mul,
  map_X,map_pow,map_taylor] at he
 have hy:=_root_.map_dvd (evalRingHom L) he
 rw[map_pow,coe_evalRingHom,eval_C,eval_comp,eval_mul,eval_pow,eval_C,eval_X,←hL,taylor_eval,
  sub_add_cancel] at hy
 exact hy
theorem adjust_value(P:Tri)(B:Bi)(z:F)(f:F[X]):
  (specialize (adjust B P) z).eval (B.map (evalRingHom z)*f) =
   B.map (evalRingHom z)^P.natDegree*(specialize P z).eval f:=by
 have hh:=congrArg (fun G:Tri=>(specialize G z).eval f) (adjust_comp B P)
 simpa only[specialize,Polynomial.map_comp,Polynomial.map_mul,map_X,map_C,
  eval_comp,eval_mul,eval_C,eval_X,map_pow,Polynomial.map_pow,eval_pow,coe_mapRingHom] using hh
theorem pin_value{A B:Bi}{e:ℕ}
  (hi:IsCoprime g (A.map (evalRingHom z)))
  (hr:g^e∣A.map (evalRingHom z)*f-B.map (evalRingHom z)):
  g^ord (g.map C) B e (adjust A P)∣(specialize P z).eval f:=by
 apply(show IsCoprime (g^ord (g.map C) B e (adjust A P))
  (A.map (evalRingHom z)^P.natDegree) from hi.pow).dvd_of_dvd_mul_left
 rw[←adjust_value]
 have h:=ord_image (mapRingHom (evalRingHom z)) (D:=g.map C) (y:=B) (adjust A P)
  (n:=e) (c:=A.map (evalRingHom z)*f) (by rwa[coe_mapRingHom,fixed_desc])
 rw[coe_mapRingHom,fixed_desc] at h
 exact h
end
/- ScaleAssignTri73 -/
section
theorem Separate.clean(h:Separate S x J π)
  (hi:∀j∈J,IsCoprime (π j) ((α j).map (evalRingHom z))):
  ∀j∈J, ¬ (π j).map C∣α j:=by
 intro j hj hd
 have ht:=_root_.map_dvd (mapRingHom (evalRingHom z)) hd
 rw[coe_mapRingHom,fixed_desc] at ht
 exact(h.prime j hj).irreducible.coprime_iff_not_dvd.mp (hi j hj) ht
end
end
end Koala73.Polar.ScaleProfile
/- Complement71 -/
section
namespace Koala73.Polar.ScaleBoard
open Polynomial Finset ScaleProfile
open scoped Polynomial Classical
variable{F:Type*} [Field F]{m E d:ℕ}{S:Finset F}{U:F[X]}
variable{q r T:Polynomial (Polynomial (Polynomial F))}
local notation "ξ" => (Polynomial.X : (F[X])[X])
theorem complement(h:T=q*r)(hn:T≠0)(ht:Fit T E d)
  (ho:∀x∈S,m≤contact T x (U.eval x)):
  ∃W,Fit q W d∧W+r.natDegree*d +
   (∑x∈S,(m-r.natDegree-contact q x (U.eval x)))≤E:=by
 subst T
 have hq:=left_ne_zero_of_mul hn
 have hr:=right_ne_zero_of_mul hn
 let w (x:F):=m-r.natDegree-contact q x (U.eval x)
 have hd:(∏x∈S,(ξ-C (C x))^(w x))∣r.leadingCoeff:=by
  apply Finset.prod_dvd_of_coprime
  · intro x _ y _ hxy
    exact(coprime hxy).pow
  intro x hx
  have hh:=ho x hx
  unfold contact at hh
  rw[ord_mul (prime_X_sub_C (C x)) hq hr] at hh
  apply dvd_trans _ (ord_lead (P:=r) (y:=C (C (U.eval x))) (u:=1)
   (prime_X_sub_C (C x)))
  apply pow_dvd_pow
  unfold w contact
  rw[mul_one]
  clear * - hh; omega
 have hl:=natDegree_le_of_dvd hd (leadingCoeff_ne_zero.mpr hr)
 rw[natDegree_prod _ _ (fun _ _=>pow_ne_zero _ (X_sub_C_ne_zero _))] at hl
 simp only[natDegree_pow,natDegree_X_sub_C,mul_one] at hl
 have hw:=grade_fit d r r.natDegree (by
  rw[coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr hr)
 rw[coeff_natDegree] at hw
 have hb:ScaleProfile.grade d (q*r)≤E:=weight_iff.mp ht
 rw[grade_mul hq hr] at hb
 refine⟨ScaleProfile.grade d q,grade_fit d q,?_⟩
 change ScaleProfile.grade d q+r.natDegree*d+(∑x∈S,w x)≤E
 omega
end Koala73.Polar.ScaleBoard
end
end
end
/- FairCost71 -/
section
set_option maxHeartbeats 800000
noncomputable section
namespace Koala73.Polar.ScaleBoard
open Finset
theorem site_floor{k a v:ℕ}(hv:v≤k):
  (min k a)^2+2*k*(a-k)≤v^2+2*k*(a-v):=by
 by_cases ht:v≤ min k a
 · have hs:(min k a)^2≤v^2+2*k*(min k a-v):=by
    calc
     _=(v+(min k a-v))^2:=by rw[Nat.add_sub_of_le ht]
     _=v^2+(v+(min k a-v)+v)*(min k a-v):=by ring
     _≤_:=by rw[Nat.add_sub_of_le ht];gcongr;omega
   rw[show a-v=min k a-v+(a-k) by omega,mul_add, ←add_assoc]
   exact Nat.add_le_add_right hs _
 · rw[Nat.sub_eq_zero_of_le (by omega:a≤k),mul_zero,add_zero]
   exact(Nat.pow_le_pow_left (by omega:min k a≤v) 2).trans (Nat.le_add_right _ _)
theorem effective{ι:Type*}{S:Finset ι}(v:ι→ℕ){k j W E d m:ℕ}
  (hl:∀x∈S,v x≤k)(hc:W+j*d+(∑x∈S,(m-j-v x))≤E):
  k*(S.card+W)+k*W-k*k*d-(∑x∈S,v x^2) ≤
   k*S.card+2*k*(E-j*d)-k*k*d-S.card*((min k (m-j))^2+2*k*((m-j)-k)):=by
 have hv:=sum_le_sum (s:=S) (fun x hx=>site_floor (a:=m-j) (hl x hx))
 rw[sum_const,smul_eq_mul,sum_add_distrib, ←Finset.mul_sum] at hv
 have hw:W+(∑x∈S,(m-j-v x))≤E-j*d:=by omega
 have hh:=Nat.mul_le_mul_left (2*k) hw
 rw[Nat.mul_add] at hh
 rw[show k*(S.card+W)+k*W=k*S.card+2*k*W by ring]
 clear * - hv hh; omega
variable{F:Type*} [Field F]{p M n E e d k W:ℕ}
theorem cap_factor[Fintype F](hc:ScaleCap F p M n E e d)(hw:W≤E)
  (hk:k≤M)(hd:k*d≤W):
  ScaleCap F p k n W (k*(n+W)+k*W-k*k*d) d:=by
 have h₁:=scale_bridge hc.bound hc.expr hk
 have h₂:k*(n+W)+k*W≤k*(n+E)+k*E:=by gcongr
 have he:k*(n+W)+k*W-k*k*d≤e:=by omega
 refine⟨hk.trans_lt hc.fac, ?_, ?_,he.trans_lt hc.characteristic, ?_⟩
 · rw[mul_assoc];omega
 · omega
 · exact(Nat.mul_le_mul he (Nat.mul_le_mul_left 2 hk)).trans_lt hc.large
end Koala73.Polar.ScaleBoard
end
end
end
/- QuotaTable71 -/
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Quota71
open Finset
def loss(k t:ℕ):ℕ:=(min k t)^2+2*k*(t-k)
def Quota(M m n E d q:ℕ):Prop:=
 ∀k j:ℕ,1≤k→k+j≤M →
  k*(k*n+2*k*(E-j*d)-k*k*d-n*loss k (m-j))≤q
structure Profile(p N L n b A d m s M E H e q:ℕ):Prop where
 available:fastSpace M E d H n m b s 1 b p
 adequate:E≤ m*A+(s*b+s*b)
 live:0<E
 degree:M<p
 bound:2*M*d≤n+2*E
 expression:M*(n+E)+M*E≤e+M*M*d
 char:e<p
 field:e*(2*M)<N
 sites:n+4*M*E+L*E<N
 quota:Quota M m n E d q
 flat:M*e≤p*q
 tight:(4*q+(4*M+1)*(A-d))*H+M*(A-d)<L*(A-d)
def scan(u q:ℕ):Bool:=
 (List.range 36).all fun k=>(List.range (36-k)).all fun j=>
  decide (k*(k*262144+2*k*(24*178469+70*u-j*(131071+u))
   - k*k*(131071+u)-262144*loss k (24-j))≤q)
theorem of_scan{u q:ℕ}(h:scan u q=true):
  Quota 35 24 262144 (24*178469+70*u) (131071+u) q:=by
 intro k j _ hkj
 have h₁:=List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
 exact of_decide_eq_true (List.all_eq_true.mp h₁ j (List.mem_range.mpr (by omega)))
theorem first:Quota 35 24 262144 (24*178469+70*11498) (131071+11498) 1441875968:=
 of_scan Kq
theorem middle:Quota 35 24 262144 (24*178469+70*11525) (131071+11525) 1444696064:=
 of_scan Kq
theorem last:Quota 35 24 262144 (24*178469+70*12245) (131071+12245) 1519898624:=
 of_scan Kq
theorem below{u q b a:ℕ}(hl:11498≤b+a)(hu:b+a≤u)(hu':u≤12245)
  (hc:Quota 35 24 262144 (24*178469+70*u) (131071+u) q):
  Quota 35 24 262144 (24*178469+70*b) (131071+b-a) q:=by
 intro k j hk hkj
 have hd:a≤131071+b:=by omega
 have hb:j*(131071+b-a)≤24*178469+70*b:=
  (Nat.mul_le_mul_right _ (by omega:j≤35)).trans (by omega)
 have he:j*(131071+u)≤24*178469+70*u:=
  (Nat.mul_le_mul_right _ (by omega:j≤35)).trans (by omega)
 have h₀:=Nat.mul_le_mul_right (u+a-b) (by omega:2*j+k≤70)
 have h₁:
   2*(24*178469+70*b-j*(131071+b-a))+k*(131071+u) ≤
   2*(24*178469+70*u-j*(131071+u))+k*(131071+b-a):=by
  zify [hd,hb,he,show b≤u+a by omega] at h₀ ⊢
  linarith only[h₀,show(b:ℤ)+a≤u by omega]
 have h₂:=Nat.mul_le_mul_left k h₁
 rw[mul_add k (2*_),mul_add k (2*_),←mul_assoc,←mul_assoc,←mul_assoc,←mul_assoc,
  mul_comm k 2] at h₂
 refine le_trans ?_ (hc k j hk hkj)
 exact Nat.mul_le_mul_left k (Nat.sub_le_sub_right (by clear * - h₂; omega) _)
end Koala73.Polar.Quota71
end
end
/- FairPrime71 -/
section
set_option maxHeartbeats 1100000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleBoard
open Polynomial Finset Koala73.Square
open scoped Polynomial Classical
variable{F:Type*} [Field F]
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable{M n E e p A d H k m h j W B L:ℕ}
variable{S s:Finset F}{U:F[X]}{f:F→F[X]}{q b r:Polynomial (Polynomial (Polynomial F))}
variable[Fintype F][CharP F p][Fact p.Prime]
theorem fee_prime(hc:ScaleCap F p M S.card E e d)
  (hs:S.card+4*M*E+L*E<Fintype.card F)(hb:M*e≤p*B)
  (hq:Quota71.Quota M m S.card E d B)
  (hn:q*r≠0)(hm:(q*r).natDegree≤M)(hw:Fit (q*r) E d)
  (ho:∀x∈S,m≤contact (q*r) x (U.eval x))
  (hi:Irreducible q)(hy:0<q.natDegree)(hz:0<highZ q):
  Fee A d (tollRate M B (A-d)) L S U q:=by
 rw[natDegree_mul hi.ne_zero (right_ne_zero_of_mul hn)] at hm
 have hk:q.natDegree≤M:=by omega
 intro t g ht hr hL
 by_cases hflat:fleck q=0
 · exact fee_fleck hc le_rfl hs hb hi.ne_zero hk (hw.factor hn (dvd_mul_right _ _)) hz hflat
    ht hr hL
 obtain⟨W,hfit,hprice⟩:=complement rfl hn hw ho
 have hw':W≤E:=by omega
 have hd:q.natDegree*d≤W:=
  (Nat.le_add_left _ _).trans (hfit _ (mt leadingCoeff_eq_zero.mp hi.ne_zero))
 have hp:=cap_factor hc hw' hk hd
 have hprim:=hi.isPrimitive hy.ne'
 let v:=fun x=>contact q x (U.eval x)
 have hl (x:F) (_:x∈S):v x≤q.natDegree:=by
  simpa only[v,contact,mul_one] using
   ScaleProfile.ord_le (y:=C (C (U.eval x))) (u:=1) (prime_X_sub_C (C x)) hprim
 have he:=(Nat.mul_le_mul_left q.natDegree (effective v hl hprice)).trans
  (hq q.natDegree r.natDegree hy hm)
 have hcard:S.card+4*q.natDegree*W+t.card*W<Fintype.card F:=by
  apply lt_of_le_of_lt _ hs
  gcongr
 have hx:=contact_flat hp le_rfl ht hr rfl hy le_rfl hfit (highZ_le.mp le_rfl)
  (test_y hi hy hp.fac) (test_z hi hy hflat) hcard hprim
 exact hx.trans ((Nat.mul_le_mul_right _ (price_small hk he)).trans (Nat.le_add_right _ _))
end Koala73.Polar.ScaleBoard
end
end
/- ScaleAssignSource73 -/
section
set_option maxRecDepth 16000
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleProfile
open Polynomial Finset
open scoped Polynomial Classical
open Koala73.Square
variable{F:Type*} [Field F]{ι κ:Type*}{S T:Finset ι}{J:Finset κ}
variable{x r:ι→F}{π:κ→F[X]}{α β:κ→(F[X])[X]}{u:κ→ℕ}
variable{P Q:Polynomial (Polynomial (Polynomial F))}{z:F}
variable{f g:F[X]}{m b d M:ℕ}
local notation "τ" => (Polynomial.X : F[X])
local notation "ξ" => (Polynomial.X : (F[X])[X])
local notation "Bi" => Polynomial (Polynomial F)
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
variable{E H w:ℕ}{v:Source F M E d H}{A B:Bi}
theorem bend_eq(v:Source F M E d H)(A:Bi):
  bend v A=C (A^(M-(relation v).natDegree))*adjust A (relation v):=by
 have hm:=(relation_small (v:=v)).1
 ext i:2
 rw[coeff_C_mul,adjust_coeff]
 have hh:(bend v A).coeff i=(relation v).coeff i*A^(M-i):=by
  by_cases hi:i<M+1
  · rw[bend,relation,ofFn_coeff_eq_val_of_lt _ hi,ofFn_coeff_eq_val_of_lt _ hi]
  rw[bend,relation,ofFn_coeff_eq_zero_of_ge _ (not_lt.mp hi),
   ofFn_coeff_eq_zero_of_ge _ (not_lt.mp hi),zero_mul]
 rw[hh]
 by_cases hi:i≤(relation v).natDegree
 · rw[mul_left_comm,←pow_add,show M-(relation v).natDegree+((relation v).natDegree-i)=M-i by omega]
 rw[coeff_eq_zero_of_natDegree_lt (not_le.mp hi),zero_mul,zero_mul,mul_zero]
theorem mark_eq(v:Source F M E d H)(A B:Bi)(i:ℕ):
  mark v A B i=A^(M-(relation v).natDegree)*(taylor B (adjust A (relation v))).coeff i:=by
 rw[mark,bend_eq,taylor_mul,taylor_C,coeff_C_mul]
theorem pin_of_marks{p D:F[X]}{t:ℕ}{v:Source F M E d H}{a c:Bi}(hp:Prime p)
  (ha:¬ p.map (C:F →+* F[X])∣a)
  (hd:p^t∣D)(hh:∀i:ℕ,i<M→(D^(M-i)).map (C:F →+* F[X])∣mark v a c i)(i:ℕ):
  (p.map (C:F →+* F[X]))^(M*t-i*t)∣(taylor c (adjust a (relation v))).coeff i:=by
 rw[←Nat.sub_mul]
 by_cases hi:i<M
 · have h:=_root_.map_dvd (mapRingHom (C (R:=F))) (pow_dvd_pow_of_dvd hd (M-i))
   rw[coe_mapRingHom,←pow_mul,mul_comm t,Polynomial.map_pow] at h
   have h':=h.trans (hh i hi)
   rw[mark_eq] at h'
   exact(lift_prime hp).pow_dvd_of_dvd_mul_left _ (fun hx=>ha ((lift_prime hp).dvd_of_dvd_pow hx)) h'
 rw[Nat.sub_eq_zero_of_le (not_lt.mp hi),zero_mul,pow_zero]
 exact one_dvd _
theorem shift_coeff{R:Type*} [CommRing R][IsDomain R][UniqueFactorizationMonoid R]
  {D a c:R}{G:R[X]}(hd:Prime D)(hg:G≠0)(hc:D∣c-a)
  (hh:∀i,D^(m-i)∣(taylor a G).coeff i)(j:ℕ):
  D^(m-j)∣(taylor c G).coeff j:=by
 obtain⟨L,hL⟩:=hc
 have hu:m≤ord D a 1 G:=le_ord hd hg (by simpa only[mul_one] using hh)
 have h₁:C D^m∣(taylor a G).comp (C D*Polynomial.X):=by
  simpa only[pow_one] using dvd_trans (pow_dvd_pow (C D) hu)
   (pow_multiplicity_dvd (C D) ((taylor a G).comp (C (D^1)*Polynomial.X)))
 have h₂:C D^m∣(taylor c G).comp (C D*Polynomial.X):=by
  obtain⟨Q,hQ⟩:=h₁
  refine⟨taylor L Q,?_⟩
  have hx:=congrArg (taylor L) hQ
  rw[taylor_mul,←map_pow,taylor_C] at hx
  rw[←map_pow,←hx]
  simp only[taylor_apply,comp_assoc,add_comp,mul_comp,X_comp,C_comp]
  rw[show c=D*L+a from sub_eq_iff_eq_add.mp hL,map_add,map_mul]
  ring_nf
 rw[←map_pow,C_dvd_iff_dvd_coeff] at h₂
 have he:=h₂ j
 rw[comp_C_mul_X_coeff] at he
 by_cases hj:j≤ m
 · apply(mul_dvd_mul_iff_right (pow_ne_zero j hd.ne_zero)).mp
   rwa[←pow_add,Nat.sub_add_cancel hj]
 rw[Nat.sub_eq_zero_of_le (by omega),pow_zero]
 exact one_dvd _
theorem slots_coeff{S:Finset F}{U:F[X]}(hn:v≠0)
  (hs:slots S U M E d H m v=0)(x:F)(hx:x∈S)(j:ℕ):
  (ξ-C (C x))^(m-j)∣(taylor (C (C (U.eval x))) (relation v)).coeff j:=by
 have hc:τ-C x∣C (U.eval x)-U:=by
  rw[dvd_iff_isRoot,IsRoot.def,eval_sub,eval_C,sub_self]
 have hu:=_root_.map_dvd (mapRingHom (C (R:=F))) hc
 rw[coe_mapRingHom,Polynomial.map_sub,map_X,map_C,Polynomial.map_sub,map_C] at hu
 apply shift_coeff (prime_X_sub_C _) (relation_ne hn) hu _ j
 intro i
 by_cases hi:i< m
 · have hd:τ-C x∣nodes S:=dvd_prod_of_mem (fun i=>τ-C i) hx
   have hd':=_root_.map_dvd (mapRingHom (C (R:=F))) (pow_dvd_pow_of_dvd hd (m-i))
   rw[coe_mapRingHom,Polynomial.map_pow,Polynomial.map_sub,map_X,map_C] at hd'
   have hh:=hd'.trans (read_block (nodes_ne S) (show narrow (1:Bi) 0 from
    (Size.deg F).lift.one) (constant_height U) hs hi)
   have he:bend v 1=relation v:=by
    ext t:2
    rw[bend_eq,coeff_C_mul,adjust_coeff,one_pow,one_pow,mul_one,one_mul]
   rwa[mark,he] at hh
 rw[Nat.sub_eq_zero_of_le (not_lt.mp hi),pow_zero]
 exact one_dvd _
end Koala73.Polar.ScaleProfile
end
end
/- FairGenerate71 -/
section
set_option maxHeartbeats 1100000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleBoard
open Polynomial Finset Koala73.Square
open scoped Polynomial Classical
variable{F:Type*} [Field F]
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable{M n E e p A d H k m h j W B L:ℕ}
variable{S s:Finset F}{U:F[X]}{f:F→F[X]}{q b r:Polynomial (Polynomial (Polynomial F))}
variable{P Q:Post F}{l w w':ℕ}{t:Finset F}{g:F→F[X]}
theorem generate_contacts(ht:Instance S U g t A d)(hp:Works P w S t g)
  (hq:Works Q w' S t g)(hc:IsCoprime P.D Q.D)
  (hF:Fast P.D P.α P.β w)(hG:Fast Q.D Q.α Q.β w')
  (h:fastSpace M E d H S.card m P.D.natDegree l w Q.D.natDegree w')
  (he:E≤ m*A+(l*P.D.natDegree+l*Q.D.natDegree))(he':0<E):
  ∃q:Aj,q≠0∧q.natDegree≤M∧Fit q E d ∧
   (∀i,narrow (q.coeff i) H)∧(∀x∈S,m≤contact q x (U.eval x))∧Rooted q t g:=by
 obtain⟨v,hv,h₁,h₂,h₃⟩:=kernel_fast h U
 obtain⟨hM,hf,hh⟩:=relation_small (v:=v)
 refine⟨relation v,relation_ne hv,hM,fun i hi=>
  (hf i hi).trans (Nat.sub_le _ _),hh,?_,?_⟩
 · intro x hx
   unfold contact
   apply ScaleProfile.le_ord (prime_X_sub_C _) (relation_ne hv)
   intro j
   rw[mul_one]
   exact ScaleProfile.slots_coeff hv h₁ x hx j
 intro z hz
 obtain⟨T,hs,hA,hu⟩:=ht.rich z hz
 have hd:=forces_fast hp hq hc hF hG hz hs hu h₁ h₂ h₃
 have hw:Fit (specialize (relation v) z) (E-1) d:=hf.mapping (evalRingHom z)
 have hj:=hw.eval_le (ht.deg z hz)
 by_contra hn
 have hk:=(natDegree_le_of_dvd hd hn).trans hj
 rw[natDegree_mul (pow_ne_zero _ (nodes_ne T))
   (mul_ne_zero (pow_ne_zero _ hp.nonzero) (pow_ne_zero _ hq.nonzero)),
  natDegree_mul (pow_ne_zero _ hp.nonzero) (pow_ne_zero _ hq.nonzero),
  natDegree_pow,nodes_deg,natDegree_pow,natDegree_pow] at hk
 have:=Nat.mul_le_mul_left m hA
 omega
end Koala73.Polar.ScaleBoard
end
end
end
end
section
set_option linter.all false
set_option Elab.async false
/- Moved unchanged from the Estuary series at 39db4b51 to shorten the import path. -/
set_option linter.unusedSectionVars false
/- ScaleAssignPins73 -/
section
set_option autoImplicit false
section
set_option maxRecDepth 16000
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.ScaleProfile
open Polynomial Finset
open scoped Polynomial Classical
section
open UniqueFactorizationMonoid
variable{F:Type*} [Field F]{S T t:Finset F}
variable{U D:F[X]}{P Q:Post F}{z:F}{g:F→F[X]}
variable{m b d M E H w w' A:ℕ}
local notation "τ" => (Polynomial.X : F[X])
local notation "ξ" => (Polynomial.X : (F[X])[X])
local notation "Bi" => Polynomial (Polynomial F)
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
def poles(D:F[X]):=(normalizedFactors D).toFinset
def depth(D:F[X])(p:F[X]):=(normalizedFactors D).count p
def side(P Q:Post F)(p:F[X]):=if p∣P.D then P else Q
theorem poles_sep(hD:D≠0)(hc:IsCoprime D (nodes S)):
  Separate S id (poles D) id:=by
 have hx (p:F[X]) (hp:p∈poles D):p∈normalizedFactors D:=Multiset.mem_toFinset.mp hp
 refine⟨Set.injOn_id _,fun p hp=>prime_of_normalized_factor _ (hx p hp),?_,?_⟩
 · intro p hp q hq hne
   have hi:=(mem_normalizedFactors_iff' hD).mp (hx p hp) |>.1
   have hj:=(mem_normalizedFactors_iff' hD).mp (hx q hq) |>.1
   exact hi.coprime_iff_not_dvd.mpr (fun hd=>hne
    (mem_normalizedFactors_eq_of_associated (hx p hp) (hx q hq)
     (hi.associated_of_dvd hj hd)))
 intro i hi p hp
 have hz:τ-C i∣nodes S:=dvd_prod_of_mem (fun j=>τ-C j) hi
 exact(hc.symm.of_isCoprime_of_dvd_left hz).of_isCoprime_of_dvd_right
  (dvd_of_mem_normalizedFactors (hx p hp))
theorem packed(hD:D≠0):
  Associated (∏p∈poles D,p^depth D p) D:=by
 rw[poles]
 unfold depth
 rw[←Finset.prod_multiset_count]
 exact prod_normalizedFactors hD
theorem depth_sum(hD:D≠0):
  ∑p∈poles D,p.natDegree*depth D p=D.natDegree:=by
 have h:=(packed hD)
 have ht:(∏p∈poles D,p^depth D p).natDegree=D.natDegree:=
  le_antisymm (natDegree_le_of_dvd h.dvd hD)
   (natDegree_le_of_dvd h.symm.dvd (h.ne_zero_iff.mpr hD))
 rw[natDegree_prod _ _ (prod_ne_zero_iff.mp (h.ne_zero_iff.mpr hD))] at ht
 simpa only[natDegree_pow,Nat.mul_comm] using ht
theorem depth_dvd{p:F[X]}(hD:D≠0)(hp:p∈poles D):
  p^depth D p∣D:=
 dvd_trans (dvd_prod_of_mem (fun j=>j^depth D j) hp) (packed hD).dvd
theorem side_dvd(hP:P.D≠0)(hQ:Q.D≠0)(h:IsCoprime P.D Q.D)
  {p:F[X]}(hp:p∈poles (P.D*Q.D)):
  p^depth (P.D*Q.D) p∣(side P Q p).D:=by
 have ht:=depth_dvd (mul_ne_zero hP hQ) hp
 have hx:Prime p:=prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
 unfold side
 split
 next hl=>exact(h.of_isCoprime_of_dvd_left hl).pow_left.dvd_of_dvd_mul_right ht
 next hr=>exact(hx.irreducible.coprime_iff_not_dvd.mpr hr).pow_left.dvd_of_dvd_mul_left ht
end
/- ScaleAssignPair73 -/
section
open Koala73.Square
variable{F:Type*} [Field F]{S T t:Finset F}
variable{U D:F[X]}{P Q:Post F}{z:F}{g:F→F[X]}
variable{m b d M E H w w' A:ℕ}
local notation "τ" => (Polynomial.X : F[X])
local notation "ξ" => (Polynomial.X : (F[X])[X])
local notation "Bi" => Polynomial (Polynomial F)
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
def mass(P Q:Post F)(R:Tri):=
 contactMass (poles (P.D*Q.D)) id (fun j=>(side P Q j).α) (fun j=>(side P Q j).β)
  (depth (P.D*Q.D)) R
variable{v:Source F M E (d+2*b) H}
end
end Koala73.Polar.ScaleProfile
end
end
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Finset Polynomial
open scoped Polynomial Classical
/- PinRead71 -/
section
variable{F:Type*} [Field F]{s:Finset F}{q:ℕ}
local notation "τ" => (Polynomial.X : F[X])
def key(s:Finset F)(z:ℕ)(i:F):=(Lagrange.basis s id i).coeff z
theorem key_apply(hq:q<s.card)(z:ℕ):
  (τ^q).coeff z= ∑i∈s,i^q*key s z i:=by
 have h:(τ^q).degree<s.card:=degree_le_natDegree.trans_lt (by
  rw[natDegree_X_pow]
  exact_mod_cast hq)
 have e:=congrArg (fun g:Polynomial F=>g.coeff z)
  (Lagrange.eq_interpolate (v:=id) (Set.injOn_id _) h)
 rw[Lagrange.interpolate_apply,finsetSum_coeff] at e
 simpa only[eval_pow,eval_X,coeff_C_mul,id_eq,key] using e
theorem decode_coeff(D:Polynomial (Polynomial F))(hd:D.natDegree<s.card)(z:ℕ):
  D.coeff z= ∑i∈s,eval (C i) D*C (key s z i):=by
 simp_rw [eval_eq_sum_range' hd,sum_mul]
 rw[sum_comm]
 conv_lhs=>rw[D.as_sum_range_C_mul_X_pow' hd,finsetSum_coeff]
 refine sum_congr rfl fun j hj=> ?_
 rw[coeff_C_mul,coeff_X_pow]
 simp_rw [mul_assoc,←map_pow,←map_mul]
 rw[←mul_sum,←map_sum,←key_apply (mem_range.mp hj),coeff_X_pow]
 split<;>simp
theorem interpolate_dvd{D:Polynomial (Polynomial F)}{p:F[X]}
  (hd:D.natDegree<s.card)
  (h:∀b∈s,p∣eval (C b) D)(z:ℕ):p∣D.coeff z:=by
 rw[decode_coeff D hd]
 exact dvd_sum fun j hj=>dvd_mul_of_dvd_left (h j hj) _
open ScaleProfile
variable{A B:Polynomial (Polynomial F)}{u:ℕ}
variable{P:Polynomial (Polynomial (Polynomial F))}{z:F}{f π:F[X]}
theorem pin_coeff(hn:π≠0)(hi:IsCoprime π (A.map (evalRingHom z)))
  (hr:π^u∣A.map (evalRingHom z)*f-B.map (evalRingHom z))
  (hk:P.natDegree<s.card)(j:ℕ):
  π^(ord (π.map C) B u (adjust A P)-j*u)∣(taylor f (specialize P z)).coeff j:=by
 let D:=(taylor f (specialize P z)).comp (C (π^u)*Polynomial.X)
 let v:=ord (π.map C) B u (adjust A P)
 have hd:D.natDegree<s.card:=by
  unfold D
  rw[natDegree_comp,natDegree_taylor,natDegree_C_mul (pow_ne_zero u hn),natDegree_X,mul_one]
  exact natDegree_map_le.trans_lt hk
 have h (c:F) (_:c∈s):π^v∣eval (C c) D:=by
  unfold D
  rw[eval_comp,eval_mul,eval_C,eval_X,taylor_eval]
  apply pin_value hi
  rw[mul_add,add_sub_assoc]
  exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) hr
 have hh:=interpolate_dvd hd h j
 unfold D at hh
 rw[comp_C_mul_X_coeff,←pow_mul,mul_comm u j] at hh
 change π^(v-j*u)∣ _
 by_cases hj:j*u≤v
 · apply(mul_dvd_mul_iff_right (pow_ne_zero (j*u) hn)).mp
   rwa[←pow_add,Nat.sub_add_cancel hj]
 rw[Nat.sub_eq_zero_of_le (by omega),pow_zero]
 exact one_dvd _
end
/- PinDet71 -/
section
variable{A:Type*} [CommRing A]{P Q:A[X]}{π:A}{k v u:ℕ}
def rowStart(k v u:ℕ)(j:Fin (k+k)):ℕ:=
 j.addCases (fun l:Fin k=>v+l.val*u) (fun l:Fin k=>v+l.val*u)
def rowLoss(k u:ℕ)(j:Fin (k+k)):ℕ:=
 j.addCases (fun _:Fin k=>u) (fun _:Fin k=>0)
def expRow(v u:ℕ)(σ:Equiv.Perm (Fin (k+k)))(j:Fin (k+k)):ℕ:=
 rowStart k v u j-((σ j).val*u+rowLoss k u j)
theorem signed_sum(v u:ℕ)(σ:Equiv.Perm (Fin (k+k))):
  2*k*v-k*(k+1)*u≤ ∑j,expRow v u σ j:=by
 have hh: ∑j,rowStart k v u j ≤
   ∑j,(expRow v u σ j+((σ j).val*u+rowLoss k u j)):=
  sum_le_sum fun _ _=>by unfold expRow;omega
 rw[sum_add_distrib,sum_add_distrib,Equiv.sum_comp σ (fun j=>j.val*u),
  Fin.sum_univ_add (fun j:Fin (k+k)=>j.val*u),
  Fin.sum_univ_add (rowStart k v u),Fin.sum_univ_add (rowLoss k u)] at hh
 simp only[rowStart,rowLoss,Fin.addCases_left,Fin.addCases_right,Fin.val_natAdd,
  Fin.val_castAdd,Nat.add_mul,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
  smul_eq_mul] at hh
 apply Nat.sub_le_iff_le_add.mpr
 linarith only[hh]
theorem entry_power
  (hp:∀i,π^(v-i*u)∣P.coeff i)
  (hq:∀i,π^(v-u-i*u)∣Q.coeff i)
  (σ:Equiv.Perm (Fin (k+k)))(j:Fin (k+k)):
  π^(expRow v u σ j)∣P.sylvester Q k k (σ j) j:=by
 induction j using Fin.addCases with
 | left l=>
  simp only[sylvester,Matrix.of_apply,Fin.addCases_left,Set.mem_Icc,
   expRow,rowStart,rowLoss]
  split
  next h=>
   refine dvd_trans (pow_dvd_pow π ?_) (hq _)
   have:=Nat.mul_le_mul_right u h.1
   rw[Nat.sub_mul]
   omega
  exact dvd_zero _
 | right l=>
  simp only[sylvester,Matrix.of_apply,Fin.addCases_right,Set.mem_Icc,
   expRow,rowStart,rowLoss]
  split
  next h=>
   refine dvd_trans (pow_dvd_pow π ?_) (hp _)
   have:=Nat.mul_le_mul_right u h.1
   rw[Nat.sub_mul]
   omega
  exact dvd_zero _
theorem weighted_resultant
  (hp:∀i,π^(v-i*u)∣P.coeff i)
  (hq:∀i,π^(v-u-i*u)∣Q.coeff i)(k:ℕ):
  π^(2*k*v-k*(k+1)*u)∣resultant P Q k k:=by
 rw[resultant,Matrix.det_apply]
 apply dvd_sum
 intro σ _
 have hd: ∏j,π^(expRow v u σ j)∣ ∏j,P.sylvester Q k k (σ j) j:=
  prod_dvd_prod_of_dvd _ _ fun j _=>entry_power hp hq σ j
 rw[prod_pow_eq_pow_sum] at hd
 have hu:=(pow_dvd_pow π (signed_sum v u σ)).trans hd
 rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hh | hh<;>simpa[hh] using hu
end
/- PinSeed71 -/
section
open ScaleBoard
variable{A:Type*} [CommRing A]{π U l:A[X]}{y:A[X]}
  {q:Polynomial (Polynomial A)}{t m u:ℕ}
theorem translated(q:Polynomial (Polynomial A))(y:A[X]):
  byCoeff (speed A) (taylor y q) =
   taylor y (byCoeff (speed A) q)+taylor y (derivative q)*C (speed A y):=by
 let:Differential A[X]:=⟨speed A⟩
 have hc (b:A[X]):byCoeff (speed A) (C b)=C (speed A b):=
  Differential.mapCoeffs_C b
 have hx:byCoeff (speed A) Polynomial.X=0:=Differential.mapCoeffs_X
 have he:=rule (e:=byCoeff (speed A)) (d:=speed A) hc q (Polynomial.X+C y)
 rw[map_add,hx,hc,zero_add] at he
 simp only[taylor_apply]
 simpa only[algebraMap_eq,eval_map,comp] using he
theorem y_contact(hp:∀i,π^(t-i*u)∣(taylor y q).coeff i)(j:ℕ):
  π^(t-u-j*u)∣(taylor y (derivative q)).coeff j:=by
 have he:taylor y (derivative q)=derivative (taylor y q):=by
  rw[taylor_apply,taylor_apply,Polynomial.derivative_comp,derivative_add,derivative_X,
   derivative_C,add_zero,one_mul]
 rw[he,coeff_derivative]
 refine dvd_mul_of_dvd_left ((pow_dvd_pow π ?_).trans (hp (j+1))) _
 rw[Nat.succ_mul]
 omega
theorem x_contact(hu:0<u)(hp:∀i,π^(t-i*u)∣(taylor y q).coeff i)(j:ℕ):
  π^(t-u-j*u)∣(taylor y (byCoeff (speed A) q)).coeff j:=by
 rw[eq_sub_iff_add_eq.mpr (translated q y).symm,coeff_sub,byCoeff_at,speed_eq,coeff_mul_C]
 exact dvd_sub ((pow_dvd_pow π (by omega:t-u-j*u≤t-j*u-1)).trans
  (pow_sub_one_dvd_derivative_of_pow_dvd (hp j))) (dvd_mul_of_dvd_left (y_contact hp j) _)
theorem restore(hp:∀i,π^(t-i*u)∣(taylor y q).coeff i)(j:ℕ):
  π^(t-j*u)∣(taylor y (C l*q)).coeff j:=by
 rw[taylor_mul,taylor_C,coeff_C_mul]
 exact dvd_mul_of_dvd_right (hp j) _
theorem target(hp:∀i,π^(t-i*u)∣(taylor y q).coeff i)
  (j:ℕ):π^(t-j*u)∣(taylor y ((Polynomial.X-C U)*q)).coeff j:=by
 rw[taylor_mul,map_sub,taylor_X,taylor_C,add_sub_assoc,←map_sub,add_mul,coeff_add]
 apply dvd_add
 · cases j with
   | zero=>simp
   | succ j=>
    rw[coeff_X_mul]
    refine(pow_dvd_pow π ?_).trans (hp j)
    rw[Nat.succ_mul]
    omega
 rw[coeff_C_mul]
 exact dvd_mul_of_dvd_right (hp j) _
theorem lifted{B:Type*} [CommRing B]{p:B[X]}{v b:B}(j:ℕ)
  (hp:b^(t-j*u)∣(taylor v p).coeff j):
  (C b)^(t-j*u)∣(taylor (C v) (p.map C)).coeff j:=by
 rw[←map_taylor,coeff_map,←map_pow]
 exact map_dvd C hp
theorem rows{B:Type*} [CommRing B]{a b c:B[X]}{r v:B}
  (ha:∀i,r^(t-i*u)∣(taylor v a).coeff i)
  (hb:∀i,r^(t-i*u)∣(taylor v b).coeff i)
  (hc:∀i,r^(t-i*u)∣(taylor v c).coeff i)(j:ℕ):
  (C r)^(t-j*u)∣(taylor (C v) (cubic a b c 0)).coeff j:=by
 simp only[cubic,Polynomial.map_zero,zero_mul,add_zero,map_add,taylor_mul,taylor_C,
  coeff_add,coeff_mul_C]
 exact dvd_add (dvd_add (lifted j (ha j)) (dvd_mul_of_dvd_left (lifted j (hb j)) _))
  (dvd_mul_of_dvd_left (lifted j (hc j)) _)
theorem local_charge[IsDomain A](he:q.natDegree=m)(hm:0< m)(hu:0<u)
  (hp:∀i,π^(t-i*u)∣(taylor y q).coeff i):
  C (π^(2*m*t-m*(m+1)*u))∣seed m l U q:=by
 have hd:=natDegree_derivative_le q
 rw[he] at hd
 have he':=(natDegree_map_eq_of_injective C_injective q).trans he
 have hc:(cubic ((Polynomial.X-C U)*derivative q) (C l*byCoeff (speed A) q)
   (C l*derivative q) 0).natDegree≤ m:=by
  apply cubic_le
  · apply natDegree_mul_le.trans
    rw[natDegree_X_sub_C]
    omega
  · exact(natDegree_C_mul_le ..).trans ((byCoeff_le _ _).trans_eq he)
  · exact(natDegree_C_mul_le ..).trans (hd.trans (Nat.sub_le ..))
  simp
 rw[seed,probe,output,←Tangent.shift he' hc (C y),map_pow]
 exact weighted_resultant (fun j=>lifted j (hp j))
  (rows (target (y_contact hp)) (restore (x_contact hu hp)) (restore (y_contact hp))) m
end
end Koala73.Polar.Pin71
end
end
/- PinWarp71 -/
section
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Polynomial ScaleBoard
open scoped Polynomial Classical
variable{F:Type*} [Field F]{q:Polynomial (Polynomial F)}{c:F}
  {E d s:ℕ}{f π τ:F[X]}
theorem warp_dvd_power(hn:π≠0)(hf:f.natDegree≤E)(hh:π^s∣f):
  (warp π.natDegree c π)^s∣warp E c f:=by
 by_cases hz:f=0
 · rw[hz,warp_zero]
   exact dvd_zero _
 obtain⟨g,hg⟩:=hh
 have hgn:g≠0:=right_ne_zero_of_mul (hg ▸ hz)
 rw[hg,natDegree_mul (pow_ne_zero s hn) hgn,natDegree_pow] at hf
 have hx:=warp_mul (c:=c) (f:=π^s) (E:=s*π.natDegree)
  (by rw[natDegree_pow]) (show g.natDegree≤E-s*π.natDegree by omega)
 rw[Nat.add_sub_of_le (by omega:s*π.natDegree≤E),warp_pow le_rfl] at hx
 rw[hg,hx]
 exact dvd_mul_right _ _
theorem warp_contact(hn:π≠0)(hq:Fit q E d)(hf:f.natDegree≤d)
  (i:ℕ)(hh:π^s∣(taylor f q).coeff i):
  (warp π.natDegree c π)^s∣(taylor (warp d c f) (shift E d c q)).coeff i:=by
 rw[shift_taylor hq i hf]
 apply warp_dvd_power hn _ hh
 rw[taylor_coeff]
 exact(fit_hasse hq i).eval_le hf
theorem warp_top(hc:eval c π≠0):
  (warp π.natDegree c π).natDegree=π.natDegree:=by
 refine le_antisymm (warp_deg le_rfl) ?_
 apply le_natDegree_of_ne_zero
 rwa[warp_lead]
theorem warp_origin(hπ:π≠0)(c:F):
  IsCoprime (warp π.natDegree c π) (Polynomial.X:F[X]):=by
 apply IsCoprime.symm
 apply prime_X.coprime_iff_not_dvd.mpr
 rw[ X_dvd_iff,warp,coeff_reflect,revAt_le (Nat.zero_le _),Nat.sub_zero]
 have hn:taylor c π≠0:=fun hz=>hπ (taylor_injective c (hz.trans (map_zero _).symm))
 have ha:=leadingCoeff_ne_zero.mpr hn
 rwa[leadingCoeff,natDegree_taylor] at ha
theorem warp_sep(hπ:π≠0)(hτ:τ≠0)(hh:IsCoprime π τ)(c:F):
  IsCoprime (warp π.natDegree c π) (warp τ.natDegree c τ):=by
 obtain⟨a,b,he⟩:=hh
 let N:=max (a*π).natDegree (b*τ).natDegree
 have hn:IsCoprime (warp π.natDegree c π) (warp N c 1):=by
  rw[show warp N c 1=Polynomial.X^N by rw[warp,taylor_one,map_one,reflect_one]]
  exact(warp_origin hπ c).pow_right
 have h₁:warp π.natDegree c π∣warp N c (a*π):=by
  simpa only[pow_one] using warp_dvd_power (s:=1) (c:=c) (E:=N) (f:=a*π) hπ
   (le_max_left _ _) (by rw[pow_one];exact dvd_mul_left _ _)
 have h₂:warp τ.natDegree c τ∣warp N c (b*τ):=by
  simpa only[pow_one] using warp_dvd_power (s:=1) (c:=c) (E:=N) (f:=b*τ) hτ
   (le_max_right _ _) (by rw[pow_one];exact dvd_mul_left _ _)
 obtain⟨u,hu⟩:=h₁
 obtain⟨v,hv⟩:=h₂
 rw[←he,warp_add,hu,hv] at hn
 exact hn.of_mul_add_left_right.of_mul_right_left
end Koala73.Polar.Pin71
end
end
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Finset Polynomial
open scoped Polynomial Classical
open ScaleBoard ScaleProfile Koala73.Square
variable{F:Type*} [Field F]{m p d n E e H M A k:ℕ}{s S t:Finset F}
  {q:Polynomial (Polynomial (Polynomial F))}{U:F[X]}{f g:F→F[X]}{c:F}
  {P Q:Post F}{w w':ℕ}
/- PinLift71 -/
section
theorem swap_eval(R:Polynomial (Polynomial F))(z:F):
  eval (C z) (Bivariate.swap R)=R.map (evalRingHom z):=by
 induction R using Polynomial.induction_on' with
 | add p q hp hq=>rw[map_add,eval_add,hp,hq,Polynomial.map_add]
 | monomial n p=>
  rw[Bivariate.swap_monomial,eval_mul,eval_C,eval_map,map_monomial,coe_evalRingHom]
  simp[eval₂_at_apply,←C_mul_X_pow_eq_monomial]
theorem fixed_polynomial{R:Polynomial (Polynomial F)}{D:F[X]}
  (hh:narrow R H)(hs:H<s.card)(hd:∀z∈s,D∣R.map (evalRingHom z)):
  D.map C∣R:=by
 suffices h:Bivariate.swap (D.map C)∣Bivariate.swap R by
  obtain⟨G,hG⟩:=h
  exact⟨Bivariate.swap.symm G,Bivariate.swap.injective (by rw[map_mul,
   AlgEquiv.apply_symm_apply,hG])⟩
 rw[Bivariate.swap_map_C,C_dvd_iff_dvd_coeff]
 apply interpolate_dvd ((axis_bound.mpr hh).trans_lt hs)
 simpa only[swap_eval] using hd
theorem content_of_specialization{π:F[X]}
  (he:q.natDegree=k)(hk:0<k)
  (hh:∀i,narrow (q.coeff i) H)(hs:(2*k+1)*H<t.card)
  (hd:∀z∈t,(specialize q z).natDegree=k →
   C π∣seed k (nodes S) U (specialize q z)):
  π.map C∣(board k S U q).content:=by
 let s:=t.filter fun z=> ¬ (q.coeff k).map (evalRingHom z)=0
 have hkn:q.coeff k≠0:=by
  rw[←he,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr fun h=>hk.ne (by rwa[h,natDegree_zero] at he)
 have hcard:2*k*H<s.card:=by
  have hf:=(hh k).few hkn t
  have hc:=card_filter_add_card_filter_not (s:=t)
   (fun z=>(q.coeff k).map (evalRingHom z)=0)
  rw[add_mul,one_mul] at hs
  unfold s
  omega
 have hz:∀i,narrow ((board k S U q).coeff i) (2*k*H):=
  seed_height (m:=k) (Size.deg F) (constant_height (nodes S)) (constant_height U) hh
 apply dvd_content_iff_C_dvd.mpr
 apply(C_dvd_iff_dvd_coeff _ _).mpr
 intro i
 apply fixed_polynomial (hz i) hcard
 intro z hz'
 obtain⟨ht,hn⟩:=mem_filter.mp hz'
 have hkn':(specialize q z).natDegree=k:=by
  apply le_antisymm (natDegree_map_le.trans_eq he)
  apply le_natDegree_of_ne_zero
  rw[coeff_map]
  exact hn
 have h:C π∣specialize (board k S U q) z:=by
  rw[read_board,←seed_eq]
  exact hd z ht hkn'
 have hi:=(C_dvd_iff_dvd_coeff _ _).mp h i
 rw[specialize,coeff_map] at hi
 exact hi
end
/- PinBoard71 -/
section
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
def exponent(P Q:Post F)(q:Tri)(k:ℕ)(j:F[X]):=
 2*k*ord (j.map C) (side P Q j).β (depth (P.D*Q.D) j) (adjust (side P Q j).α q)
  - k*(k+1)*depth (P.D*Q.D) j
theorem at_pole{S':Finset F}{U' j:F[X]}
  (hp:Works P w S t g)(hq:Works Q w' S t g)(hc:IsCoprime P.D Q.D)
  (hg:∀z∈t,(g z).natDegree≤d)
  (he:q.natDegree=k)(hk:0<k)(ht:k<t.card)
  (hfit:Fit q E d)(hh:∀i,narrow ((shift E d (C c) q).coeff i) H)
  (hs:(2*k+1)*H<t.card)(hj:j∈poles (P.D*Q.D)):
  ((warp j.natDegree c j).map C)^(exponent P Q q k j) ∣
   (board k S' U' (shift E d (C c) q)).content:=by
 let u:=depth (P.D*Q.D) j
 have hu:0<u:=Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hj)
 have hj':=side_dvd hp.nonzero hq.nonzero hc hj
 have hj'':j∣(side P Q j).D:=(dvd_pow_self _ hu.ne').trans hj'
 have hjn:j≠0:=((poles_sep (mul_ne_zero hp.nonzero hq.nonzero)
   (hp.free.mul_left hq.free)).prime j hj).ne_zero
 have hsides:∃w,Works (side P Q j) w S t g:=by
  unfold side
  split
  · exact⟨_,hp⟩
  exact⟨_,hq⟩
 obtain⟨w,hw⟩:=hsides
 rw[←Polynomial.map_pow]
 apply content_of_specialization (shift_deg.trans he) hk hh hs
 intro z hz hdeg
 apply local_charge (y:=warp d c (g z)) hdeg hk hu
 intro i
 rw[specialize,shift_map,coe_evalRingHom,eval_C]
 apply warp_contact hjn (hfit.mapping (evalRingHom z)) (hg z hz)
 exact pin_coeff hjn ((hw.clean z hz).of_isCoprime_of_dvd_left hj'')
  (hj'.trans (hw.residue z hz)) (he.trans_lt ht) i
end
end Koala73.Polar.Pin71
end
end
/- PinDegree71 -/
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Finset
open Polynomial ScaleProfile
open scoped Polynomial Classical
variable{F:Type*} [Field F]{S:Finset F}{c:F}{J:Finset F[X]}
 {t:F→ℕ}{p:F[X]→ℕ}{G:Polynomial (Polynomial F)}
local notation "τ" => (Polynomial.X : F[X])
theorem warp_cross{i:F}{j:F[X]}(hi:i≠c)
  (h:IsCoprime (τ-C i) j):
  IsCoprime (τ-C ((i-c)⁻¹)) (warp j.natDegree c j):=by
 apply(prime_X_sub_C _).coprime_iff_not_dvd.mpr
 intro hd
 have hz:eval ((i-c)⁻¹) (warp j.natDegree c j)=0:=dvd_iff_isRoot.mp hd
 apply(prime_X_sub_C _).coprime_iff_not_dvd.mp h
 apply dvd_iff_isRoot.mpr
 change eval i j=0
 rw[←warp_at le_rfl hi,hz,zero_mul]
theorem warp_polynomial{g:F[X]}(h:Separate S id J id)(hc:c∉S)
  (hv:∀j∈J,eval c j≠0)(hg:g≠0)
  (hs:∀i∈S,(τ-C ((i-c)⁻¹))^(t i)∣g)
  (hp:∀j∈J,(warp j.natDegree c j)^(p j)∣g):
  (∑i∈S,t i) + ∑j∈J,j.natDegree*p j≤g.natDegree:=by
 have hl:IsCoprime (∏i∈S,(τ-C ((i-c)⁻¹))^(t i))
   (∏j∈J,(warp j.natDegree c j)^(p j)):=
  IsCoprime.prod_left fun i hi=>IsCoprime.prod_right fun j hj=>
   (warp_cross (i:=i) (c:=c) (j:=j) (fun e=>hc (e ▸ hi)) (h.cross i hi j hj)).pow
 have hx:(∏i∈S,(τ-C ((i-c)⁻¹))^(t i))∣g:=by
  refine Finset.prod_dvd_of_coprime ?_ hs
  intro i _ k _ hne
  have hij:(i-c)⁻¹≠(k-c)⁻¹:=fun he=>
   hne (sub_left_injective (inv_injective he))
  exact(isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hij).isUnit).pow
 have hy:(∏j∈J,(warp j.natDegree c j)^(p j))∣g:=
  Finset.prod_dvd_of_coprime (fun i hi j hj hn=>
   (warp_sep (h.prime i hi).ne_zero (h.prime j hj).ne_zero (h.pair i hi j hj hn) c).pow) hp
 have hu:=natDegree_le_of_dvd (hl.mul_dvd hx hy) hg
 have hs' (i) (_:i∈S):=pow_ne_zero (t i) (X_sub_C_ne_zero ((i-c)⁻¹))
 have hp' (j) (hj:j∈J):(warp j.natDegree c j)^(p j)≠0:=
  pow_ne_zero _ (fun he=>(h.prime j hj).ne_zero
   (warp_inj _ _ (he.trans (warp_zero c j.natDegree).symm)))
 rw[natDegree_mul (prod_ne_zero_iff.mpr hs') (prod_ne_zero_iff.mpr hp'),
  natDegree_prod _ _ hs',natDegree_prod _ _ hp'] at hu
 refine le_trans ?_ hu
 apply Nat.add_le_add
 · exact sum_le_sum (fun i _=>by rw[natDegree_pow,natDegree_X_sub_C,mul_one])
 exact sum_le_sum (fun j hj=>by rw[natDegree_pow,warp_top (hv j hj),mul_comm])
theorem warp_degree(h:Separate S id J id)(hc:c∉S)
  (hv:∀j∈J,eval c j≠0)(hg:G≠0)
  (hs:∀i∈S,(Polynomial.X-C (C ((i-c)⁻¹)))^(t i)∣G)
  (hp:∀j∈J,((warp j.natDegree c j).map C)^(p j)∣G):
  (∑i∈S,t i) + ∑j∈J,j.natDegree*p j≤G.natDegree:=by
 let a:=(Bivariate.swap G).natDegree
 have hn:(Bivariate.swap G).coeff a≠0:=by
  rw[show a=_ from rfl,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr ((map_ne_zero_iff _ Bivariate.swap.injective).mpr hg)
 have hh:((Bivariate.swap G).coeff a).natDegree≤G.natDegree:=by
  apply(axis_bound (q:=Bivariate.swap G)).mp
  exact le_of_eq (congrArg natDegree (Bivariate.swap.symm_apply_apply G))
 apply le_trans _ hh
 refine warp_polynomial h hc hv hn ?_ (fun j hj=>lift_column (hp j hj) a)
 intro i hi
 apply lift_column
 rw[Polynomial.map_sub,map_X,map_C]
 exact hs i hi
end Koala73.Polar.Pin71
end
end
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Finset Polynomial
open scoped Polynomial Classical
open ScaleBoard ScaleProfile Koala73.Square
variable{F:Type*} [Field F]{m p d n E e H M A k:ℕ}{s S t:Finset F}
  {q:Polynomial (Polynomial (Polynomial F))}{U:F[X]}{f g:F→F[X]}{c:F}
  {P Q:Post F}{w w':ℕ}
/- PinCharge71 -/
section
local notation "Tri" => Polynomial (Polynomial (Polynomial F))
def charge(S:Finset F)(U:F[X])(P Q:Post F)(q:Tri)(k:ℕ):=
 (∑x∈S,ScaleBoard.contact q x (U.eval x)^2) +
  ∑j∈poles (P.D*Q.D),j.natDegree*exponent P Q q k j
theorem charge_mass(hp:P.D≠0)(hq:Q.D≠0)(he:Q.D.natDegree=P.D.natDegree):
  (∑x∈S,ScaleBoard.contact q x (U.eval x)^2)+2*k*ScaleProfile.mass P Q q ≤
   charge S U P Q q k+2*P.D.natDegree*k*(k+1):=by
 have hd:=depth_sum (mul_ne_zero hp hq)
 rw[natDegree_mul hp hq,he,←two_mul] at hd
 rw[charge,add_assoc,←hd,ScaleProfile.mass,contactMass,mul_sum,sum_mul,sum_mul,←sum_add_distrib]
 apply Nat.add_le_add_left
 apply sum_le_sum
 intro j hj
 simp only[id_eq]
 rw[mul_left_comm (2*k),mul_assoc j.natDegree _ k,mul_assoc j.natDegree _ (k+1),←mul_add]
 apply Nat.mul_le_mul_left
 rw[exponent,mul_assoc (depth (P.D*Q.D) j),mul_comm (depth (P.D*Q.D) j)]
 omega
theorem charge_move{S':Finset F}{U':F[X]}
  (hp:Works P w S t g)(hq:Works Q w' S t g)(hcop:IsCoprime P.D Q.D)
  (hg:∀z∈t,(g z).natDegree≤d)
  (hh:∀i,narrow ((shift E d (C c) q).coeff i) H)
  (hroom:(2*k+1)*H<t.card)(ht:k<t.card)
  (hv:eval c (P.D*Q.D)≠0)
  (hc:c∉S)(he:q.natDegree=k)(hm:0<k)
  (hx:Fit q E d)(hprim:q.IsPrimitive)
  (hs:∀x∈S,(x-c)⁻¹∈S')(hu:∀x∈S,U'.eval ((x-c)⁻¹)=U.eval x/(x-c)^d)
  (hn:board k S' U' (shift E d (C c) q)≠0):
  charge S U P Q q k≤(board k S' U' (shift E d (C c) q)).content.natDegree:=by
 have hq':q≠0:=by
  intro h
  rw[h,natDegree_zero] at he
  exact hm.ne he
 have hgood (j:F[X]) (hj:j∈poles (P.D*Q.D)):eval c j≠0:=by
  obtain⟨r,hr⟩:=UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors
   (Multiset.mem_toFinset.mp hj)
  rw[hr,eval_mul] at hv
  exact left_ne_zero_of_mul hv
 unfold charge
 apply warp_degree (t:=fun i=>ScaleBoard.contact q i (U.eval i)^2) (p:=exponent P Q q k) (poles_sep (mul_ne_zero hp.nonzero hq.nonzero) (hp.free.mul_left hq.free))
  hc hgood (mt content_eq_zero_iff.mp hn)
 · intro x h
   refine at_site (shift_deg.trans he) hm ?_ (hs x h) (hu x h) ?_
   · simpa only[ScaleBoard.contact,he,mul_one] using
      ord_le (y:=C (C (U.eval x))) (u:=1) (prime_X_sub_C (C x)) hprim
   intro j
   have hs':=contact_shift (y:=U.eval x) (show x≠c by intro h';exact hc (h' ▸ h)) hx hq'
   apply dvd_trans (pow_dvd_pow _ (Nat.sub_le_sub_right hs' j))
   simpa only[ScaleBoard.contact,mul_one] using
    ord_coeff (P:=shift E d (C c) q) (u:=1) (y:=C (C (U.eval x/(x-c)^d)))
     (prime_X_sub_C (C ((x-c)⁻¹))) j
 exact fun j hj=>at_pole hp hq hcop hg he hm ht hx hh hroom hj
end
/- PinFlat71 -/
section
variable[Fintype F][CharP F p]
theorem contact_flat(h₁:Works P w S t g)(h₂:Works Q w' S t g)
  (hcop:IsCoprime P.D Q.D)(hdeg:Q.D.natDegree=P.D.natDegree)
  (hg:∀z∈t,(g z).natDegree≤d)(hroom:(2*m+1)*H<t.card)(ht':m<t.card)
  (hc:ScaleCap F p M n E e d)(hn:S.card≤n)
  (ht:Instance S U f s A d)(hr:Rooted q s f)
  (he:q.natDegree=m)(hm:0< m)(hM:m≤M)
  (hx:Fit q E d)(hz:∀i,narrow (q.coeff i) H)
  (hy:resultant q (derivative q) m m≠0)(hb:resultant q (fleck q) m m≠0)
  (hcard:n+2*P.D.natDegree+4*M*E+s.card*E<Fintype.card F)(hprim:q.IsPrimitive):
  s.card*(A-d)≤priceTag M (e-charge S U P Q q m) (A-d)*H:=by
 let R:=resultant q (derivative q) m m*resultant q (fleck q) m m
 have hR:R.natDegree≤4*M*E:=by
  let v:=Size.deg F[X]
  have hq:v.lift.ok q E:=hx.limit
  have h₁:=v.res m m hq (v.der_ok hq)
  have h₂:=v.res m m hq (show v.lift.ok (fleck q) E from hx.fleck_ok.limit)
  apply le_trans (v.mul h₁ h₂)
  rw[show m*E+m*E+(m*E+m*E)=4*m*E by ring]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hM)
 have hw (z:F) (hz:z∈s):(slope q f z).natDegree≤E:=by
  have hk:Fit (specialize q z) E d:=hx.mapping (evalRingHom z)
  exact(hk.dy.eval_le (ht.deg z hz)).trans (Nat.sub_le _ _)
 let D:=P.D*Q.D
 have hD:D≠0:=mul_ne_zero h₁.nonzero h₂.nonzero
 have hd:D.roots.toFinset.card≤2*P.D.natDegree:=by
  apply Multiset.toFinset_card_le _ |>.trans
  apply(card_roots' _).trans
  rw[show D=P.D*Q.D from rfl,natDegree_mul h₁.nonzero h₂.nonzero,hdeg,two_mul]
 have hsize:=(card_union_le S D.roots.toFinset).trans (Nat.add_le_add hn hd)
 obtain⟨c,hbad,hc₁,hc₂⟩:=choose_point R (s:=s) (slope q f) (mul_ne_zero hy hb)
  hR hw (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hsize _) _) hcard)
 have hcs:c∉S:=fun h=>hbad (mem_union_left _ h)
 have hcd:eval c (P.D*Q.D)≠0:=fun h=>hbad (mem_union_right _
  (Multiset.mem_toFinset.mpr ((mem_roots hD).mpr h)))
 obtain⟨S',U',hS',hU',hs',hu',htm⟩:=move_exact ht hcs
 have hp:(speed F) (C c)=0:=by rw[speed_eq,derivative_C]
 have hv:=hx.shifting (C c)
 have hz':∀i,narrow ((shift E d (C c) q).coeff i) H:=
  (Size.deg F).shift_ok (q:=q) (E:=E) (d:=d) (c:=C c) (natDegree_C _).le hz
 dsimp only[R] at hc₁
 rw[eval_mul] at hc₁
 refine ScaleBoard.bill hc (hS'.le.trans hn) (hU'.trans hn) htm (hr.move hx ht.deg c)
  (shift_deg.trans he) hm hM hv hz' ?_ ?_
  (make_top hx (hm.trans_eq he.symm) hr ht.deg hc₂) (charge_move h₁ h₂ hcop hg hz' hroom ht'
   hcd hcs he hm hx hprim hs' hu')
 · intro h
   apply(left_ne_zero_of_mul hc₁)
   rw[←shift_sep (c:=C c) hx,h,eval_zero]
 intro h
 apply(right_ne_zero_of_mul hc₁)
 rw[fleck,←shift_check hx hp]
 rw[fleck] at h
 rw[h,eval_zero]
end
end Koala73.Polar.Pin71
end
end
/- PinCost71 -/
section
set_option maxRecDepth 16000
set_option maxHeartbeats 800000
noncomputable section
namespace Koala73.Polar.Pin71
open Finset
theorem effective {ι : Type*} {S : Finset ι} (v : ι → ℕ) {k j W A d b m P «Z» : ℕ}
  (hl:∀x∈S,v x≤k)
  (hc:W+j*(d-2*b)+(∑x∈S,(m-j-v x))≤ m*A+P)
  (hd:2*b≤d)(he:j*(d-2*b)≤ m*A)
  (hz : (∑ x ∈ S, v x ^ 2) + 2*k*P ≤ «Z» + 2*b*k*(k+1)) :
  k*(S.card+W)+k*W-k*k*d-«Z» ≤
   k*S.card+2*b*k+2*k*(m*A-j*(d-2*b))-k*k*(d-2*b)-S.card*Quota71.loss k (m-j):=by
 have hv:=sum_le_sum (s:=S) (fun x hx=>ScaleBoard.site_floor (a:=m-j) (hl x hx))
 rw[sum_const,smul_eq_mul,sum_add_distrib, ←Finset.mul_sum] at hv
 have hw:W+(∑x∈S,(m-j-v x))≤ m*A-j*(d-2*b)+P:=by omega
 have hh:=Nat.mul_le_mul_left (2*k) hw
 rw[Nat.mul_add,Nat.mul_add (2*k) _ P] at hh
 have hcost:k*k*d=k*k*(d-2*b)+2*b*k*k:=by
  rw[show 2*b*k*k=k*k*(2*b) by ring, ←Nat.mul_add,Nat.sub_add_cancel hd]
 rw[Nat.mul_add _ k 1,Nat.mul_one] at hz
 rw[show k*(S.card+W)+k*W=k*S.card+2*k*W by ring,Quota71.loss]
 clear * - hz hv hh hcost; omega
end Koala73.Polar.Pin71
end
end
/- PinQuotaTable71 -/
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Finset
def Quota(M m n b A d₀ q:ℕ):Prop:=
 ∀k j:ℕ,1≤k→k+j≤M →
  k*(k*n+2*b*k+2*k*(m*A-j*d₀)-k*k*d₀-n*Quota71.loss k (m-j))≤q
structure Profile(p N L n b A d m M E H e q:ℕ):Prop where
 available:fastSpace M E d H n m b M 1 b p
 adequate:E≤ m*A+(M*b+M*b)
 live:0<E
 degree:M<p
 bound:2*M*d≤n+2*E
 expression:M*(n+E)+M*E≤e+M*M*d
 char:e<p
 field:e*(2*M)<N
 sites:n+2*b+4*M*E+L*E<N
 quota:Quota M m n b A (d-2*b) q
 flat:M*e≤p*q
 tight:(4*q+(4*M+1)*(A-d))*H+M*(A-d)<L*(A-d)
 base:2*b≤d
 low:M*(d-2*b)≤ m*A
 room:(2*M+1)*H<L
def scan(u q:ℕ):Bool:=
 (List.range 42).all fun k=>(List.range (42-k)).all fun j=>
  decide (k*(k*262144+2*u*k+2*k*(28*178469-j*(131071-u))
   - k*k*(131071-u)-262144*Quota71.loss k (28-j))≤q)
theorem of_scan{u q:ℕ}(h:scan u q=true):
  Quota 41 28 262144 u 178469 (131071-u) q:=by
 intro k j _ hkj
 have h₁:=List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
 exact of_decide_eq_true (List.all_eq_true.mp h₁ j (List.mem_range.mpr (by omega)))
theorem first:Quota 41 28 262144 11306 178469 (131071-11306) 1375361469:=
 of_scan (by decide+kernel)
theorem middle:Quota 41 28 262144 11317 178469 (131071-11317) 1375921732:=
 of_scan (by decide+kernel)
theorem last:Quota 41 28 262144 11497 178469 (131071-11497) 1385089672:=
 of_scan (by decide+kernel)
theorem below{u q b a:ℕ}(hu:b+a≤u)
  (hc:Quota 41 28 262144 u 178469 (131071-u) q):
  Quota 41 28 262144 b 178469 (131071+b-a-2*b) q:=by
 have hb:b≤u:=by omega
 have hd:131071-u≤131071+b-a-2*b:=by omega
 intro k j hk hkj
 refine le_trans ?_ (hc k j hk hkj)
 apply Nat.mul_le_mul_left
 have h₁:=Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 hb)
 have h₂:=Nat.mul_le_mul_left (2*k)
  (Nat.sub_le_sub_left (Nat.mul_le_mul_left j hd) (28*178469))
 have h₃:=Nat.mul_le_mul_left (k*k) hd
 clear * - h₁ h₂ h₃; omega
end Koala73.Polar.Pin71
end
end
/- PinPrime71 -/
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Finset Polynomial
open scoped Polynomial Classical
open ScaleBoard ScaleProfile Koala73.Square
variable{F:Type*} [Field F]{m p d n E e H M A k:ℕ}{s S t:Finset F}
  {q:Polynomial (Polynomial (Polynomial F))}{U:F[X]}{f g:F→F[X]}{c:F}
  {P Q:Post F}{w w':ℕ}
variable{B:ℕ}{r:Polynomial (Polynomial (Polynomial F))}
variable[Fintype F][CharP F p][Fact p.Prime]
theorem fee_prime(h:Profile p (Fintype.card F) t.card S.card P.D.natDegree A d m M E H e B)
  (h₁:Works P w S t g)(h₂:Works Q w' S t g)
  (hcop:IsCoprime P.D Q.D)(hdeg:Q.D.natDegree=P.D.natDegree)
  (hg:∀z∈t,(g z).natDegree≤d)
  (hn:q*r≠0)(hm:(q*r).natDegree≤M)(hw:Fit (q*r) E d)(hh:highZ (q*r)≤H)
  (ho:ScaleProfile.grade d q+r.natDegree*(d-2*P.D.natDegree) +
     (∑x∈S,(m-r.natDegree-ScaleBoard.contact q x (U.eval x))) ≤
      m*A+ScaleProfile.mass P Q q)
  (hi:Irreducible q)(hy:0<q.natDegree)(hz:0<highZ q):
  Fee A d (tollRate M B (A-d)) t.card S U q:=by
 have hc:ScaleCap F p M S.card E e d:=
  ⟨h.degree,h.bound,h.expression,h.char,h.field⟩
 rw[natDegree_mul hi.ne_zero (right_ne_zero_of_mul hn)] at hm
 rw[highZ_mul hi.ne_zero (right_ne_zero_of_mul hn)] at hh
 have hk:q.natDegree≤M:=by omega
 intro s f ht hr hL
 by_cases hflat:fleck q=0
 · have hs:S.card+4*M*E+t.card*E<Fintype.card F:=by have:=h.sites;omega
   exact fee_fleck hc le_rfl hs h.flat hi.ne_zero hk (hw.factor hn (dvd_mul_right _ _))
    hz hflat ht hr hL
 let W:=ScaleProfile.grade d q
 have hfit:=grade_fit d q
 have hw':W≤E:=weight_iff.mp (hw.factor hn (dvd_mul_right _ _))
 have hd:q.natDegree*d≤W:=
  (Nat.le_add_left _ _).trans (hfit _ (mt leadingCoeff_eq_zero.mp hi.ne_zero))
 have hp:=cap_factor hc hw' hk hd
 have hprim:=hi.isPrimitive hy.ne'
 let v:=fun x=>ScaleBoard.contact q x (U.eval x)
 have hl (x:F) (_:x∈S):v x≤q.natDegree:=by
  simpa only[v,ScaleBoard.contact,mul_one] using
   ScaleProfile.ord_le (y:=C (C (U.eval x))) (u:=1) (prime_X_sub_C (C x)) hprim
 have he':r.natDegree*(d-2*P.D.natDegree)≤ m*A:=
  (Nat.mul_le_mul_right _ (show r.natDegree≤M by omega)).trans h.low
 have he:=(Nat.mul_le_mul_left q.natDegree (effective v hl ho h.base he'
  (charge_mass h₁.nonzero h₂.nonzero hdeg))).trans
  (h.quota q.natDegree r.natDegree hy hm)
 have hcard:S.card+2*P.D.natDegree+4*q.natDegree*W+s.card*W<Fintype.card F:=by
  apply lt_of_le_of_lt _ h.sites
  gcongr
 have hroom:(2*q.natDegree+1)*highZ q<t.card:=by
  apply lt_of_le_of_lt _ h.room
  gcongr
  omega
 have hkt:q.natDegree<t.card:=by
  apply lt_of_le_of_lt _ hroom
  exact(show q.natDegree≤2*q.natDegree+1 by omega).trans (Nat.le_mul_of_pos_right _ hz)
 have hx:=contact_flat h₁ h₂ hcop hdeg hg hroom hkt hp le_rfl ht hr rfl hy le_rfl
  hfit (highZ_le.mp le_rfl) (test_y hi hy hp.fac) (test_z hi hy hflat) hcard hprim
 exact hx.trans ((Nat.mul_le_mul_right _ (price_small hk he)).trans (Nat.le_add_right _ _))
end Koala73.Polar.Pin71
end
end
section
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Polynomial Finset Koala73.Square ScaleProfile
open scoped Polynomial Classical
variable{F:Type*} [Field F]
/- PinGenerateMass71 -/
section
variable{M E A d H m w w':ℕ}{S t:Finset F}{U:F[X]}{g:F→F[X]}
variable{P Q:Post F}{q b r:Polynomial (Polynomial (Polynomial F))}
theorem companion_cost
  (sep:Separate S id (poles (P.D*Q.D)) id)
  (ha:∀j∈poles (P.D*Q.D), ¬ j.map C∣(side P Q j).α)
  (hπ:(P.D*Q.D).natDegree=2*P.D.natDegree)
  (hn:q≠0)(hb:2*P.D.natDegree≤d)
  (hq:ScaleProfile.grade d q≤ m*A+ScaleProfile.mass P Q q)
  (ho:∀x∈S,m≤ScaleBoard.contact q x (U.eval x))
  (hne:P.D*Q.D≠0)(he:q=b*r):
  ScaleProfile.grade d b+r.natDegree*(d-2*P.D.natDegree) +
   (∑x∈S,(m-r.natDegree-ScaleBoard.contact b x (U.eval x)))≤ m*A+ScaleProfile.mass P Q b:=by
 subst q
 have hn₁:=left_ne_zero_of_mul hn
 have hn₂:=right_ne_zero_of_mul hn
 have hD: ∑j∈poles (P.D*Q.D),(id j).natDegree*depth (P.D*Q.D) j
   = 2*P.D.natDegree:=(depth_sum hne).trans hπ
 have hcost:=sep.lift_cost (d:=d-2*P.D.natDegree) (r:=fun x=>U.eval x)
  (α:=fun j=>(side P Q j).α) (β:=fun j=>(side P Q j).β) hD hn₂
 rw[Nat.sub_add_cancel hb] at hcost
 change ScaleProfile.mass P Q r+r.natDegree*(d-2*P.D.natDegree) +
  (∑x∈S,(ScaleBoard.contact r x (U.eval x)-r.natDegree))≤ScaleProfile.grade d r at hcost
 have hsum:
   (∑x∈S,(m-r.natDegree-ScaleBoard.contact b x (U.eval x))) ≤
   ∑x∈S,(ScaleBoard.contact r x (U.eval x)-r.natDegree):=by
  apply sum_le_sum
  intro x hx
  have hr:ScaleBoard.contact (b*r) x (U.eval x) =
    ScaleBoard.contact b x (U.eval x)+ScaleBoard.contact r x (U.eval x):=
   ord_mul (prime_X_sub_C _) hn₁ hn₂
  have:=ho x hx
  clear * - hr this; omega
 have hmass:ScaleProfile.mass P Q (b*r)=ScaleProfile.mass P Q b+ScaleProfile.mass P Q r:=
  contactMass_mul sep.prime ha hn₁ hn₂
 rw[grade_mul hn₁ hn₂,hmass] at hq
 omega
end
/- PinGenerate71 -/
section
local notation "Aj" => Polynomial (Polynomial (Polynomial F))
variable{M E A d H m w w':ℕ}{S t:Finset F}{U:F[X]}{g:F→F[X]}
variable{P Q:Post F}
theorem generate_contacts(ht:Instance S U g t A d)(hp:Works P w S t g)
  (hq:Works Q w' S t g)(hc:IsCoprime P.D Q.D)
  (hF:Fast P.D P.α P.β w)(hG:Fast Q.D Q.α Q.β w')
  (h:fastSpace M E d H S.card m P.D.natDegree M w Q.D.natDegree w')
  (he:E≤ m*A+(M*P.D.natDegree+M*Q.D.natDegree))(he':0<E)
  (hT:t.Nonempty)(hh:Q.D.natDegree=P.D.natDegree)
  (hb:2*P.D.natDegree≤d):
  ∃q:Aj,q≠0∧q.natDegree≤M∧Fit q E d ∧
   (∀i,narrow (q.coeff i) H)∧Rooted q t g ∧
   ∀b r:Aj,q=b*r →
    ScaleProfile.grade d b+r.natDegree*(d-2*P.D.natDegree) +
     (∑x∈S,(m-r.natDegree-ScaleBoard.contact b x (U.eval x))) ≤
      m*A+ScaleProfile.mass P Q b:=by
 obtain⟨v,hv,h₁,h₂,h₃⟩:=kernel_fast h U
 obtain⟨hM,hf,hz⟩:=relation_small (v:=v)
 have hrel:=relation_ne hv
 refine⟨relation v,hrel,hM,fun i hi=>(hf i hi).trans (Nat.sub_le _ _),hz,?_,?_⟩
 · intro z hz'
   obtain⟨T,hs,hA,hu⟩:=ht.rich z hz'
   have hd:=forces_fast hp hq hc hF hG hz' hs hu h₁ h₂ h₃
   have hw:Fit (specialize (relation v) z) (E-1) d:=hf.mapping (evalRingHom z)
   have hj:=hw.eval_le (ht.deg z hz')
   by_contra hn
   have hk:=(natDegree_le_of_dvd hd hn).trans hj
   rw[natDegree_mul (pow_ne_zero _ (nodes_ne T))
     (mul_ne_zero (pow_ne_zero _ hp.nonzero) (pow_ne_zero _ hq.nonzero)),
    natDegree_mul (pow_ne_zero _ hp.nonzero) (pow_ne_zero _ hq.nonzero),
    natDegree_pow,nodes_deg,natDegree_pow,natDegree_pow] at hk
   have:=Nat.mul_le_mul_left m hA
   omega
 obtain⟨z,hz'⟩:=hT
 have hn:=mul_ne_zero hp.nonzero hq.nonzero
 have sep:=poles_sep hn (hp.free.mul_left hq.free)
 let J:=poles (P.D*Q.D)
 let u:=depth (P.D*Q.D)
 let α:=fun p=>(side P Q p).α
 let β:=fun p=>(side P Q p).β
 have hπ:(P.D*Q.D).natDegree=2*P.D.natDegree:=by
  rw[natDegree_mul hp.nonzero hq.nonzero,hh,two_mul]
 have hsides (j:F[X]):∃w,Works (side P Q j) w S t g ∧
   Fast (side P Q j).D (α j) (β j) w∧(side P Q j).exam M E d H M w v=0:=by
  have Hs:side P Q j=P∨side P Q j=Q:=by unfold side;split<;>simp
  unfold α β
  rcases Hs with h|h
  · refine⟨w,?_⟩
    rw[h]
    exact⟨hp,hF,h₂⟩
  refine⟨w',?_⟩
  rw[h]
  exact⟨hq,hG,h₃⟩
 have hi (j:F[X]) (hj:j∈J):IsCoprime (id j) ((α j).map (evalRingHom z)):=by
  obtain⟨w,h,_,_⟩:=hsides j
  have hj':j∣(side P Q j).D:=by
   have hm:depth (P.D*Q.D) j≠0:=
    (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hj)).ne'
   exact(dvd_pow_self j hm).trans (side_dvd hp.nonzero hq.nonzero hc hj)
  exact(h.clean z hz').of_isCoprime_of_dvd_left hj'
 have ha:=sep.clean hi
 have hpins (j:F[X]) (hj:j∈J) (i:ℕ):
   (id j).map C^(M*u j-i*u j)∣(taylor (β j) (adjust (α j) (relation v))).coeff i:=by
  obtain⟨w,h,f,r⟩:=hsides j
  exact pin_of_marks (sep.prime j hj) (ha j hj) (side_dvd hp.nonzero hq.nonzero hc hj)
   (fun _ hi=>read_latch h.nonzero h.first h.second f r hi) i
 have hm:=contactMass_ge sep.prime hrel hpins
 change (∑j∈poles (P.D*Q.D),j.natDegree*depth (P.D*Q.D) j)*M ≤
  ScaleProfile.mass P Q (relation v) at hm
 rw[depth_sum hn,hπ,two_mul,add_mul,mul_comm P.D.natDegree] at hm
 have hgrade:ScaleProfile.grade d (relation v)≤ m*A+ScaleProfile.mass P Q (relation v):=by
  rw[hh] at he
  exact le_trans (weight_iff.mp hf) (by omega)
 have ho (x:F) (hx:x∈S):m≤ScaleBoard.contact (relation v) x (U.eval x):=by
  apply le_ord (prime_X_sub_C _) hrel
  intro j
  rw[mul_one]
  exact slots_coeff hv h₁ x hx j
 exact fun _ _ heq=>companion_cost sep ha hπ hrel hb hgrade ho hn heq
end
end Koala73.Polar.Pin71
end
end
/- PinChord71 -/
section
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Polynomial Finset
open scoped Polynomial Classical
def Impossible(F:Type*)[Field F][Fintype F](p:ℕ):Prop:=
 ∀{S t:Finset F} {U:F[X]} {g:F→F[X]} {P Q:Post F}
  {A d m M E H e B:ℕ},
  Instance S U g t A d→ Works P 1 S t g→ Works Q p S t g→IsCoprime P.D Q.D →
  Fast P.D P.α P.β 1→Fast Q.D Q.α Q.β p→Q.D.natDegree=P.D.natDegree →
  0<M→t.Nonempty →
  Profile p (Fintype.card F) t.card S.card P.D.natDegree A d m M E H e B→False
end Koala73.Polar.Pin71
end
end
/- PinImpossible71 -/
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Polar.Pin71
open Finset Polynomial
open scoped Polynomial Classical
open ScaleBoard ScaleProfile Koala73.Square
variable{F:Type*} [Field F]{m p d n E e H M A k:ℕ}{s S t:Finset F}
  {q:Polynomial (Polynomial (Polynomial F))}{U:F[X]}{f g:F→F[X]}{c:F}
  {P Q:Post F}{w w':ℕ}
variable{B:ℕ}{r:Polynomial (Polynomial (Polynomial F))}
variable[Fintype F][CharP F p][Fact p.Prime]
theorem impossible:Pin71.Impossible F p:=by
 intro S t U g P Q A d m M E H e B ht hp hq hc hF hG hh hM hT h
 obtain⟨q,hn,hm,hf,hz,hr,ho⟩:=generate_contacts (m:=m) (M:=M) (E:=E) (H:=H)
  ht hp hq hc hF hG (by rw[hh];exact h.available) (by rw[hh];exact h.adequate)
  h.live hT hh h.base
 have hpay:Fee A d (tollRate M B (A-d)) t.card S U q:=by
  apply fee_all _ hn
  · intro b he hi hy hZ
    obtain⟨r,rfl⟩:=he
    intro t' g' h₁ h₂ h₃
    exact fee_prime h hp hq hc hh ht.deg hn hm hf (highZ_le.mpr hz) (ho b r rfl)
     hi hy hZ h₁ h₂ h₃
  unfold tollRate
  exact(Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_add_left _ _)
 exact h.tight.not_ge ((hpay ht hr le_rfl).trans (Nat.add_le_add
  (Nat.mul_le_mul_left _ (highZ_le.mpr hz)) (Nat.mul_le_mul_right _ hm)))
end Koala73.Polar.Pin71
end
end
end
end
section
set_option Elab.async false
set_option linter.all false
set_option linter.unusedSectionVars false
/- Adapted from the slope argument in Estuary001, 026, 027 and 029 at 39db4b51. -/
/- HemlockTable71 -/
noncomputable section
namespace Koala73.Slices.Orbit.Hemlock7101
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
section
open Koala73.Polar
def scan(b u q:ℕ):Bool:=
 (List.range 55).all fun k=>(List.range (55-k)).all fun j=>
  decide (k*(k*(247500+(u-4368))+2*b*k+2*k*(39*178295-j*(131071-u))
   - k*k*(131071-u)-247500*Quota71.loss k (39-j))≤q)
theorem below{b a e v u q:ℕ}(hl:4368≤b)(hb:b≤v)
  (ht:b+a+e≤u)(h:scan v u q=true):
  Pin71.Quota 54 39 (247500+a+e) b 178295 (131071+b-a-2*b) q:=by
 have hd:131071-u≤131071+b-a-2*b:=by omega
 intro k j _ hkj
 have h₁:=List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
 refine le_trans ?_ (of_decide_eq_true (List.all_eq_true.mp h₁ j (List.mem_range.mpr (by omega))))
 apply Nat.mul_le_mul_left
 have hz:=Nat.mul_le_mul_left k (show 247500+a+e≤247500+(u-4368) by omega)
 have hx:=Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 hb)
 have hy:=Nat.mul_le_mul_left (2*k)
  (Nat.sub_le_sub_left (Nat.mul_le_mul_left j hd) (39*178295))
 have hw:=Nat.mul_le_mul_left (k*k) hd
 have hn:=Nat.mul_le_mul_right (Quota71.loss k (39-j)) (show 247500≤247500+a+e by omega)
 clear * - hz hx hy hw hn; omega
theorem scan15091:scan 15091 15091 3977093349=true :=Kq
end
/- HemlockRate71 -/
section
open Finset Koala73.Polar
theorem toll_c(n H:ℕ):toll 54 H n 39 0=780*n*(H+1):=by
 rw[toll_formula,mul_zero,add_zero,show(∑i:Fin 39,(39-i.val))=780 by decide+kernel]
theorem toll_p(b H p:ℕ)(h:54*p≤H):
  feeFast 54 H b 54 p=1485*b*(H+1)+27720*b*p:=
 fast_exact (t:=26235) h Kq Kq Kq
theorem supply_lower(E d H:ℕ):
  55*E*(H+1)≤ supply 54 E d H+1485*d*(H+1):=
 supply_floor (M:=54) Kq E d H
theorem room_enough(b a e H:ℕ)
  (hh:54*2130706433≤H)
  (hc:780*(247500+a+e)*(H+1)+(1485*b*(H+1)+27720*b*1+
    (1485*b*(H+1)+27720*b*2130706433))+1485*(131071+b-a)*(H+1) <
    55*(39*178295+108*b)*(H+1)):
  fastSpace 54 (39*178295+108*b) (131071+b-a) H (247500+a+e) 39 b 54 1 b 2130706433:=by
 rw[fastSpace,toll_c,toll_p b H 1 (by omega),toll_p b H _ hh]
 exact Nat.add_lt_add_iff_right.mp (hc.trans_le (supply_lower ..))
abbrev Covers(b a e H q:ℕ):=Pin71.Profile 2130706433 Box71.fieldSize73
 173268438984718289 (247500+a+e) b 178295 (131071+b-a) 39 54
 (39*178295+108*b) H 600000000 q
theorem profile{b a e:ℕ}(hb:4368≤b)(hu:b+a≤15091)
  (hd:127607≤131071+b-a)(he:e=0):∃H q,Covers b a e H q:=by
 subst e
 refine⟨300000000000,3977093349,room_enough _ _ _ _ (by decide) ?_,?_,?_,by decide,
   ?_,?_,by decide,?_,?_,below hb (by omega) (by omega) scan15091,by decide,?_,?_,?_,?_⟩ <;>
   (try simp only[Box71.fieldSize73])<;>omega
end
end Koala73.Slices.Orbit.Hemlock7101
end
end
section
set_option linter.all false
set_option Elab.async false
/- Moved unchanged from the Estuary series at 39db4b51 to shorten the import path. -/
set_option linter.unusedSectionVars false
/- Carry71 -/
section
set_option autoImplicit false
section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable{u:Words}{f g h:Decoders}{s t:Finset K}{a b n:ℕ}
open Twin
variable{P Q R:Form3}{z:K}{i:I}
variable{E:Type} [CommRing E]
variable{w y c:K}{T:Descent u f s t P Q R w}{C:Conductor T}
namespace Kernel
variable(G:Kernel C)
theorem fixed_list_full{D:Polynomial K}(hD:Generator G.loss (turn G.loss) D):
  ∃r' g',Scalar r' g' t (131071+G.B.natDegree-G.toll D) ∧
   (∀z∈t,T.g z-T.g w=(G.loss*D)*g' z) ∧
   ∀z∈t,zeros u f z⊆marks r' (g' z):=by
 have hn:=mul_ne_zero G.loss_ne hD.nonzero
 have hi:NoSites (G.loss*D):=by
  intro i
  rw[Polynomial.eval_mul]
  exact mul_ne_zero (G.loss_sites i) (hD.sites i)
 have hf:turn (G.loss*D)=G.loss*D:=(map_mul turn _ _).trans hD.acts.symm
 choose! g' hg using G.length hD
 let r':=fun i=>(T.word i-Polynomial.eval (P1.node i) (T.g w)) /
  Polynomial.eval (P1.node i) (G.loss*D)
 refine⟨r',g',⟨⟨?_,?_,?_,T.mass⟩,?_,?_⟩,hg,?_⟩
 · intro z hz y hy he
   apply T.inj hz hy
   suffices T.g z-T.g w=T.g y-T.g w from sub_left_inj.mp this
   rw[hg z hz,hg y hy,he]
 · intro z hz
   by_cases ha:g' z=0
   · simp[ha]
   have hx:=(Polynomial.natDegree_sub_le (T.g z) (T.g w)).trans
    (max_le (T.degree hz) (T.degree T.center))
   rw[hg z hz,Polynomial.natDegree_mul hn ha,
    Polynomial.natDegree_mul G.loss_ne hD.nonzero,G.loss_degree] at hx
   obtain⟨ha',hb'⟩:=C.size
   have hc:=G.splitL
   unfold toll fee
   clear * - hx ha' hb' hc; omega
 · intro z hz
   apply(T.scalar.mass z hz).trans
   apply card_le_card
   intro i hi'
   refine mem_filter.mpr ⟨mem_univ i,(eq_div_iff (hi i)).mpr ?_⟩
   rw[mul_comm,←Polynomial.eval_mul,←hg z hz,Polynomial.eval_sub,(mem_filter.mp hi').2]
 · intro i
   dsimp only[r']
   rw[map_div₀,map_sub,T.prime,←eval_turn,←eval_turn,hf,T.fixed w T.center]
 · intro z hz
   apply mul_left_cancel₀ hn
   have hx:=congrArg turn (hg z hz)
   rw[map_sub,T.fixed z hz,T.fixed w T.center,map_mul,hf] at hx
   exact hx.symm.trans (hg z hz)
 · intro z hz i hi₀
   refine mem_filter.mpr ⟨mem_univ i,(eq_div_iff (hi i)).mpr ?_⟩
   rw[mul_comm,←Polynomial.eval_mul,←hg z hz,Polynomial.eval_sub,T.hit hz hi₀]
end Kernel
end Koala73.Slices.Orbit
end
end
/- SlopeIdentity71 -/
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Twin
open MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable{u:Words}{f g:Decoders}{s:Finset K}
variable{ν:Type} [Fintype ν]{w:ν→ℕ}{a b d t h n:ℕ}
open Soft.Twist (p σ)
variable{P Q R:Form3}
open Koala73.Square
variable{T S W:Line u}
open Soft.Twist (primeMap)
theorem nw8K{t:Finset K}(h:Critical u f t)(hs:Family u f s):
  ∃G P Q R:Form3,G≠0∧thin 8 G∧Reduced P Q R ∧
   ∀z∈s,value z G≠0→value z P*f z+value z Q*primeMap f z=value z R:=by
 obtain⟨T,ht⟩:=join h
 have hl:short T:=ht
 obtain⟨ha,hb⟩:=hl.live h
 obtain⟨G,P,Q,R,hg,hp,hq,hr,hpr⟩:=extract ha T.B T.R
 have hpn:P≠0:=right_ne_zero_of_mul (hp ▸ ha:G*P≠0)
 have hqn:Q≠0:=right_ne_zero_of_mul (hq ▸ hb:G*Q≠0)
 have hthin:thin 8 G:=⟨(deg_le hpn hp 1).trans hl.thinA.1,(deg_le hpn hp 2).trans hl.thinA.2⟩
 refine⟨G,P,Q,R,hg,hthin,⟨hpr,hpn,hqn,fun i=>(small_factor hg hp i).trans (ht.1 i),
  fun i=>(small_factor hg hq i).trans (ht.2.1 i),
  fun i=>(small_factor hg hr i).trans (ht.2.2 i)⟩,?_⟩
 intro z hz hn
 have hL:=hl.allowed.compare hs z hz
 rw[hp,hq,hr,map_mul,map_mul,map_mul,mul_assoc,mul_assoc,←mul_add] at hL
 exact mul_left_cancel₀ hn hL
end Koala73.Slices.Twin
end
end
section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable{u:Words}{f g h:Decoders}{s t:Finset K}{a b n:ℕ}
open Twin
variable{P Q R:Form3}{z:K}{i:I}
variable{E:Type} [CommRing E]
section
open Koala73.Square
/- SlopeMark71 -/
section
private theorem nB4Z(U:Finset I)(B:I→Finset K)(i:I)(z:K)
  (hi:i∈U)(hz:z∈B i):z∈U.biUnion B:=
 mem_biUnion.mpr ⟨i,hi,hz⟩
theorem ne8s(h:Family u f s){G:Form3}(hg:G≠0)(hg':thin 8 G)
  (hr:Reduced P Q R)
  (he:∀z∈s,value z G≠0→value z P*f z+value z Q*primeMap f z=value z R)
  (J:Finset I)(hJ:∀i,defect u P Q R i≠0→i∈J)
  (hcost:8+p*8+J.card*n≤ s.card-b)(hb:133021931750570104≤b)
  (hcst:∀i,(s.filter (fun z=>Twin.point z (defect u P Q R i)=0∧defect u P Q R i≠0)).card≤n):
  ∃t⊆s,b≤t.card∧Marked u f t P Q R:=by
 let B (i:I):=s.filter fun z=>Twin.point z (defect u P Q R i)=0∧defect u P Q R i≠0
 let E:=s.filter fun z=>value z G=0
 let L:=E ∪ J.biUnion B
 have hc:L.card≤8+p*8+J.card*n:=by
  refine(card_union_le ..).trans (Nat.add_le_add (hg'.few (by decide) hg s) ?_)
  exact card_biUnion_le_card_mul _ _ _ (fun i _=>hcst i)
 have hn (z:K) (hz:z∈s \ L):value z G≠0:=by
  intro hv
  exact(mem_sdiff.mp hz).2 (mem_union.mpr (.inl (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,hv⟩)))
 have hd:describes f (s \ L) P Q R:=
  fun z hz=>he z (mem_sdiff.mp hz).1 (hn z hz)
 have hmass:b≤(s \ L).card:=by
  clear hd hn hcst hJ he hr hg' hg h
  have hl:=le_card_sdiff L s
  have hp:0<8+p*8+J.card*n:=by omega
  omega
 refine⟨s \ L,sdiff_subset,hmass,Family.sub h (show s \ L⊆s from sdiff_subset),hb.trans hmass,hr,?_,hd⟩
 intro z hz i hi
 by_contra hbad
 have hi':z∈B i:=mem_filter.mpr ⟨(mem_sdiff.mp hz).1,hit_zero hi (hd z hz),hbad⟩
 have hiu:i∈J:=hJ i hbad
 have hbi:z∈J.biUnion B:=nB4Z J B i z hiu hi'
 exact(mem_sdiff.mp hz).2 (mem_union.mpr (.inr hbi))
end
/- SlopeCost71 -/
section
theorem nB6y{m:ℕ}(hs:142007246494427711≤ m):
  8+p*8+(univ:Finset I).card*(8+p*8)≤ m-133021931750570104:=by
 have hc:(univ:Finset I).card=262144:=card_univ.trans IRSProfile.card_index
 rw[hc]
 exact(show 8+p*8+262144*(8+p*8)≤142007246494427711-133021931750570104 by decide+kernel).trans
  (Nat.sub_le_sub_right hs 133021931750570104)
end
end
section
theorem noh0(h:Marked u f s P Q R)(hs:173316889118321015≤ s.card):
  ∃t⊆s,173316884856908147≤t.card∧ ∀z∈t,Clean P Q z:=by
 obtain⟨h₁,h₂,h₃,h₄,_⟩:=affine h
 let D:=drops s P ∪ drops s Q
 have hb:=drops_bound ⟨h₁.le.trans (by decide),h₂⟩ h.red.lp s
 have hc:=drops_bound ⟨h₃,h₄.le.trans (by decide)⟩ h.red.lq s
 have hd:D.card≤(1+p*1)+(1+p*1):=
  (card_union_le ..).trans (Nat.add_le_add hb hc)
 refine⟨s \ D,sdiff_subset,?_,?_⟩
 · refine le_trans ?_ (le_card_sdiff _ _)
   exact(show 173316884856908147≤173316889118321015-((1+p*1)+(1+p*1))
    by decide+kernel).trans ((Nat.sub_le_sub_right hs _).trans (Nat.sub_le_sub_left hd _))
 intro z hz
 obtain⟨hs,hn⟩:=mem_sdiff.mp hz
 unfold D at hn
 simp only[mem_union,drops,mem_filter,hs,true_and,not_or,not_not] at hn
 exact⟨hn.1,hn.2,norm_identity h z⟩
theorem nog9(h:Marked u f s P Q R)(hs:173316889118321015≤ s.card):
  ∃t⊆s,173268438984718289≤t.card∧ ∀z∈t,Clear P Q z:=by
 obtain⟨t,hs,ht,hc⟩:=noh0 h hs
 let D:=t.filter (fun z=>Twin.point z (deltaSeed P Q)=0)
 obtain⟨ha,hb⟩:=delta_cap h
 have he:encode (deltaSeed P Q)≠0:=
  fun hn=>deltaSeed_ne h (encode_zero _ (ha.trans_lt (by decide)) hn)
 have hd:D.card≤22737+p*22737:=by
  refine le_trans ?_ ((encode_degree _).trans (Nat.add_le_add ha (Nat.mul_le_mul_left _ hb)))
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero he Function.injective_id.injOn
  intro z hz
  change ((Polynomial.evalRingHom z).comp encode) (deltaSeed P Q)=0
  rw[point_eq]
  exact(mem_filter.mp hz).2
 refine⟨t \ D,Subset.trans sdiff_subset hs,le_trans ?_ (le_card_sdiff _ _),?_⟩
 · exact(show 173268438984718289≤173316884856908147-(22737+p*22737)
    by decide+kernel).trans ((Nat.sub_le_sub_right ht _).trans (Nat.sub_le_sub_left hd _))
 intro z hz
 obtain⟨hm,hn⟩:=mem_sdiff.mp hz
 exact⟨hc z hm,at_delta (hc z hm) (fun he=>hn (mem_filter.mpr ⟨hm,he⟩))⟩
end
end Koala73.Slices.Orbit
end
end
/- ChallisCount71 -/
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
open Twin
variable{u:Words}{f g:Decoders}{s t:Finset K}
variable{P Q R:Form3}{z w:K}{J:Finset I}
namespace Challis71
local instance (priority:=high):DecidableEq I:=Classical.typeDecidableEq _
theorem restore(h:Marked u f t P Q R)(hf:Family u f s)
  (hJ:∀i,defect u P Q R i≠0→i∈J)
  (hj:J.card+widthPair P Q≤33699):describes f s P Q R:=by
 intro z hz
 by_contra hn
 let L:=value z P*f z+value z Q*primeMap f z-value z R
 have hd:L.natDegree≤131071+widthPair P Q:=by
  have h₁:=(value_degree z P).trans (le_max_left (degreeOf 0 P) (degreeOf 0 Q))
  have h₂:=(value_degree z Q).trans (le_max_right (degreeOf 0 P) (degreeOf 0 Q))
  have hu:=Soft.poly_bound hf z hz
  have hv:(primeMap f z).natDegree≤131071:=Polynomial.natDegree_map_le.trans hu
  refine(Polynomial.natDegree_sub_le ..).trans (max_le ?_ ((value_degree z R).trans h.height))
  rw[add_comm 131071]
  exact(Polynomial.natDegree_add_le ..).trans (max_le
   (Polynomial.natDegree_mul_le.trans (Nat.add_le_add h₁ hu))
   (Polynomial.natDegree_mul_le.trans (Nat.add_le_add h₂ hv)))
 have hr:(zeros u f z \ J).card≤L.natDegree:=by
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
   (show L≠0 from sub_ne_zero.mpr hn) P1.node.injective.injOn
  intro i hi
  obtain⟨hi,hout⟩:=mem_sdiff.mp hi
  have ht:defect u P Q R i=0:=by
   by_contra h'
   exact hout (hJ i h')
  have ha:=sub_eq_zero.mp (show Polynomial.eval (P1.node i) (f z) -
   (u 0 i+z*u 1 i)=0 from (mem_filter.mp hi).2)
  have he:=mix_site h ht z z
  rw[mix_self] at he
  unfold L primeMap
  rw[Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,
   Soft.Twist.conjugate,ha,←he,sub_self]
 have hm:176547≤(zeros u f z).card:=hf.mass z hz
 have hs:=card_le_card_sdiff_add_card (s:=zeros u f z) (t:=J)
 omega
theorem restore_marked(h:Marked u f t P Q R)(hf:Family u f s)
  (hsize:173495193024837437≤ s.card)
  (hJ:∀i,defect u P Q R i≠0→i∈J)(hj:J.card+widthPair P Q≤33699):
  ∃S⊆s,s.card≤S.card+J.card*(1+p*1)∧Marked u f S P Q R:=by
 have hd:=restore h hf hJ hj
 let E (i:I):=s.filter fun z=>Twin.point z (defect u P Q R i)=0∧defect u P Q R i≠0
 have hc:(J.biUnion E).card≤J.card*(1+p*1):=
  card_biUnion_le_card_mul J E _ (fun i _=>precise_cost h i s)
 have hs:s.card≤(s \ J.biUnion E).card+J.card*(1+p*1):=
  (card_le_card_sdiff_add_card (s:=s) (t:=J.biUnion E)).trans (Nat.add_le_add_left hc _)
 refine⟨s \ J.biUnion E,sdiff_subset,hs,hf.sub sdiff_subset,?_,h.red,?_,
  fun z hz=>hd z (mem_sdiff.mp hz).1⟩
 · rw[show 1+p*1=2130706434 by decide+kernel] at hs
   omega
 intro z hz i hi
 by_contra hbad
 have he:z∈E i:=mem_filter.mpr ⟨(mem_sdiff.mp hz).1,hit_zero hi
  (hd z (mem_sdiff.mp hz).1),hbad⟩
 exact(mem_sdiff.mp hz).2 (mem_biUnion.mpr ⟨i,hJ i hbad,he⟩)
variable{T:Descent u f s t P Q R w}{C₀:Conductor T}
theorem q_line(G:Kernel C₀)(z:K):
  value z Q=value 0 Q+Polynomial.C z*(value 1 Q-value 0 Q):=by
 apply mul_right_cancel₀ G.ratio_ne
 rw[add_mul,mul_assoc (Polynomial.C z),sub_mul,G.scale_eq z,G.scale_eq 0,G.scale_eq 1,
  G.scale_linear z]
 ring
theorem p_line(G:Kernel C₀)(z:K):
  value z P=value 0 P+Polynomial.C (σ z)*(value 1 P-value 0 P):=by
 have hC:turn (Polynomial.C z)=Polynomial.C (σ z):=Polynomial.map_C ..
 apply mul_right_cancel₀ (show turn (value w Q)≠0 from
  Polynomial.map_ne_zero (T.good w T.center).right.1)
 rw[add_mul,mul_assoc (Polynomial.C (σ z)),sub_mul,aligned T.h z w,aligned T.h 0 w,
  aligned T.h 1 w,q_line G z,map_add turn,map_mul turn,map_sub turn,hC]
 ring
def linePoly(A B:Polynomial K):Polynomial Form2:=
 A.map MvPolynomial.C+Polynomial.C (MvPolynomial.X 0)*B.map MvPolynomial.C
theorem line_degree(A B:Polynomial K)(j:Fin 2)(l:ℕ):
  degreeOf j ((linePoly A B).coeff l)≤ if j=0 then 1 else 0:=by
 rw[linePoly,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_map,
  Polynomial.coeff_map]
 exact(degreeOf_add_le ..).trans (max_le (by simp)
  ((degreeOf_mul_C_le ..).trans_eq (degreeOf_X ..)))
theorem constant_map(A:Polynomial K)(z:K):
  (A.map (MvPolynomial.C:K →+* Form2)).map (Twin.point z)=A:=by
 rw[Polynomial.map_map,show(Twin.point z).comp MvPolynomial.C=RingHom.id K by
  ext c
  simp[Twin.point],Polynomial.map_id]
theorem read_line(A B:Polynomial K)(z:K):
  (linePoly A B).map (Twin.point z)=A+Polynomial.C z*B:=by
 rw[linePoly,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
  constant_map,constant_map]
 simp[Twin.point]
theorem clear_of_tests(h:Marked u f s P Q R)
  {D Y₁:Polynomial K}(hD:D≠0)(hq:value z Q=D*Y₁)
  (h₀:Polynomial.resultant (value z P) D (degreeOf 0 P) D.natDegree≠0)
  (h₁:Polynomial.resultant (value z P) Y₁ (degreeOf 0 P)
   (degreeOf 0 P-D.natDegree)≠0):Clear P Q z:=by
 have hh:=norm_identity h z
 have hpos:=positive h
 have hy:Y₁≠0:=by
  intro hz
  apply h₁
  rw[hz,Polynomial.resultant_zero_right,zero_pow (by omega:degreeOf 0 P≠0),zero_mul]
 have hn:value z Q≠0:=hq.trans_ne (mul_ne_zero hD hy)
 have hp:value z P≠0:=by
  intro hz
  apply(cycle_height (neg_ne_zero.mpr hn) 6).1
  rw[←hh,hz,cycleProd,zero_mul]
 have he:=(cycle_height hp 6).2
 rw[hh,(cycle_height (neg_ne_zero.mpr hn) 6).2,Polynomial.natDegree_neg] at he
 have hm:(value z Q).natDegree=D.natDegree+Y₁.natDegree:=by
  rw[hq,Polynomial.natDegree_mul hD hy]
 have htop:(value z P).natDegree=degreeOf 0 P:=by
  apply le_antisymm (value_degree z P)
  by_contra! hlt
  exact h₁ (Polynomial.resultant_eq_zero_of_lt_lt _ _ _ _ hlt (by omega))
 have hy':Y₁.natDegree=degreeOf 0 P-D.natDegree:=by omega
 have hq':(value z Q).natDegree=degreeOf 0 Q:=by
  rw[←equal_degree h]
  omega
 refine⟨⟨⟨hp,htop⟩,⟨hn,hq'⟩,hh⟩,?_⟩
 rw[hq]
 apply IsCoprime.mul_right
 · by_contra hbad
   apply h₀
   rw[←htop]
   exact Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl hp,hbad⟩
 by_contra hbad
 apply h₁
 rw[←hy',←htop]
 exact Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl hp,hbad⟩
theorem roots_bound(H:Form2)(φ:K→K)(hi:Function.Injective φ)
  (hn:Twin.point (φ w) H≠0)(S:Finset K):
  (S.filter fun z=>Twin.point (φ z) H=0).card≤degreeOf 0 H+p*degreeOf 1 H:=by
 have he:encode H≠0:=by
  intro hz
  apply hn
  rw[←Twin.point_eq,RingHom.comp_apply,hz,map_zero]
 refine le_trans ?_ (encode_degree H)
 apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero he hi.injOn
 intro z hz
 change ((Polynomial.evalRingHom (φ z)).comp encode) H=0
 rw[Twin.point_eq]
 exact(mem_filter.mp hz).2
theorem clear_cost(G:Kernel C₀)(S:Finset K):
  ∃U⊆S,S.card≤U.card +
   ((degreeOf 0 P-G.B.natDegree)*(1+p*1)+2*G.B.natDegree) ∧
   ∀z∈U,Clear P Q z:=by
 let D:=turn G.B
 have hD:D≠0:=Polynomial.map_ne_zero G.b_ne
 have hb:D.natDegree=G.B.natDegree:=turn_degree _
 let e:=degreeOf 0 P
 let m:=e-D.natDegree
 let A:=value 0 P
 let B:=value 1 P-A
 obtain⟨U,hU⟩:=G.fixed 0
 obtain⟨V,hV⟩:=G.fixed 1
 let Y₁:=fun z:K=>U+Polynomial.C z*(V-U)
 have hq (z:K):value z Q=D*Y₁ z:=by
  rw[q_line G z,hU,hV]
  unfold D Y₁
  ring
 let H₀:=(linePoly A B).resultant (D.map MvPolynomial.C) e D.natDegree
 let H₁:=(layers P).resultant (linePoly U (V-U)) e m
 have he₀ (z:K):
   Twin.point (σ z) H₀=Polynomial.resultant (value z P) D e D.natDegree:=by
  unfold H₀
  rw[←Polynomial.resultant_map_map,constant_map,read_line]
  exact congrArg (fun X₁=>Polynomial.resultant X₁ D e D.natDegree) (p_line G z).symm
 have he₁ (z:K):Twin.point z H₁=Polynomial.resultant (value z P) (Y₁ z) e m:=by
  unfold H₁
  rw[←Polynomial.resultant_map_map,read_line,value_apply]
 have hw:=T.good w T.center
 have htop:(value w P).natDegree=e:=hw.left.2
 have hy:Y₁ w≠0:=right_ne_zero_of_mul ((hq w).symm.trans_ne hw.right.1)
 have hy':(Y₁ w).natDegree=m:=by
  have hh:=hw.right.2
  rw[hq,Polynomial.natDegree_mul hD hy,←equal_degree T.h] at hh
  unfold m e
  omega
 have hr:IsCoprime (value w P) (D*Y₁ w):=by rw[←hq];exact hw.rel
 have hn₀:Twin.point (σ w) H₀≠0:=by
  rw[he₀,←htop]
  exact fun hn=>(Polynomial.resultant_eq_zero_iff.mp hn).2 hr.of_mul_right_left
 have hn₁:Twin.point (id w) H₁≠0:=by
  rw[id_eq,he₁,←htop,←hy']
  exact fun hn=>(Polynomial.resultant_eq_zero_iff.mp hn).2 hr.of_mul_right_right
 obtain⟨ha,hb',_⟩:=affine T.h
 have h₀ (j:Fin 2):degreeOf j H₀≤D.natDegree*(if j=0 then 1 else 0):=by
  refine(bound_result j (linePoly A B) (D.map MvPolynomial.C) e D.natDegree
   (if j=0 then 1 else 0) 0 (line_degree A B j)
   (fun l=>by rw[Polynomial.coeff_map];simp)).trans ?_
  rw[mul_zero,zero_add]
 have h₁:degreeOf 0 H₁≤e:=by
  refine(bound_result 0 (layers P) (linePoly U (V-U)) e m 0 1
   (fun l=>(degreeOf_coeff_finSuccEquiv P 0 l).trans ha.le)
   (line_degree U (V-U) 0)).trans ?_
  simp
 have h₂:degreeOf 1 H₁≤ m:=by
  refine(bound_result 1 (layers P) (linePoly U (V-U)) e m 1 0
   (fun l=>(degreeOf_coeff_finSuccEquiv P 1 l).trans hb')
   (line_degree U (V-U) 1)).trans ?_
  simp
 let bad₀:=S.filter fun z=>Twin.point (σ z) H₀=0
 let bad₁:=S.filter fun z=>Twin.point z H₁=0
 have hd₀:bad₀.card≤D.natDegree:=by
  refine(roots_bound H₀ σ σ.injective hn₀ S).trans ?_
  have h₃:degreeOf 0 H₀≤D.natDegree:=by simpa using h₀ 0
  have h₄:degreeOf 1 H₀=0:=by simpa using h₀ 1
  rw[h₄,mul_zero,add_zero]
  exact h₃
 have hd₁:bad₁.card≤e+p*m:=
  (roots_bound H₁ id Function.injective_id hn₁ S).trans
   (Nat.add_le_add h₁ (Nat.mul_le_mul_left _ h₂))
 refine⟨S \ (bad₀ ∪ bad₁),sdiff_subset,?_,?_⟩
 · have hsize:=card_le_card_sdiff_add_card (s:=S) (t:=bad₀ ∪ bad₁)
   have hbound:=(card_union_le bad₀ bad₁).trans (Nat.add_le_add hd₀ hd₁)
   have hdeg:D.natDegree≤e:=by
    have hval:=hw.right.2
    rw[hq,Polynomial.natDegree_mul hD hy,←equal_degree T.h] at hval
    unfold e
    omega
   have hz:e=m+G.B.natDegree:=by unfold m;omega
   have htotal:D.natDegree+(e+p*m) =
     (e-G.B.natDegree)*(1+p*1)+2*G.B.natDegree:=by
    rw[hb,hz,Nat.add_sub_cancel]
    ring
   exact hsize.trans (Nat.add_le_add_left (hbound.trans_eq htotal) _)
 intro z hz
 have hn:=(mem_sdiff.mp hz).2
 have hs:=(mem_sdiff.mp hz).1
 refine clear_of_tests T.h hD (hq z) ?_ ?_
 · have hz':Twin.point (σ z) H₀≠0:=
    fun he=>hn (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hs,he⟩)))
   rw[he₀] at hz'
   exact hz'
 · have hz':Twin.point z H₁≠0:=
    fun he=>hn (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hs,he⟩)))
   rw[he₁] at hz'
   exact hz'
end Challis71
end Koala73.Slices.Orbit
end
end
end
end
section
set_option Elab.async false
set_option linter.all false
set_option linter.unusedSectionVars false
/- Adapted from the slope argument in Estuary001, 026, 027 and 029 at 39db4b51. -/
/- ChallisGrid7101 -/
section
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
section
noncomputable section
namespace Koala73.Slices.Orbit.Sail.ChallisGrid7101
open Finset Koala73.Trim
end Koala73.Slices.Orbit.Sail.ChallisGrid7101
end
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Sail.ChallisGrid7101
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
local instance (priority:=high):DecidableEq I:=Classical.typeDecidableEq _
variable{r:I→K}{g:Decoders}{t u:Finset K}{d:ℕ}{S:Finset I}
def Present(r:I→K)(g:Decoders)(t:Finset K)(S:Finset I):Prop:=
 ∀z∈t,178295≤(S ∩ marks r (g z)).card
section
open Sail
attribute [local irreducible] Trim.width Trim.count Trim.supply
end
section
open Screen (OnCurve sees readErrors baseF shift_inj shift_ne)
open Koala73.Window (errors spanCost span_le)
variable{J:Type}{x:K→J→Generic}{B:Screen.Forms J}{G:ℕ→ Screen.Forms J}
def level(d:ℕ):=(178295-d)*(178295-d)
def price(e m n:ℕ):=178295*(e*m+spanCost e*n)
def priced(d e m n:ℕ):=price e m n+level d*(m+n)
theorem error_eq(h:OnCurve x g u B G d){z:K}(hz:z∈sees x B u)
  (hd:(g z).natDegree≤d):
  errors S (readErrors d r B G) (x z)=S \ marks r (g z):=by
 obtain⟨hu,hb⟩:=mem_filter.mp hz
 ext i
 simp only[errors,mem_sdiff,marks,mem_filter,mem_univ,true_and,
  Screen.value h hu hd,mul_ne_zero_iff,pow_ne_zero _ hb,ne_eq,(map_eq_zero_iff _ baseF.injective),
  sub_eq_zero,not_false_eq_true]
theorem separate(hg:Packet r g t d){y z:K}(hz:z∈t)(hy:y∈t)
  (hne:g z≠g y){H:Finset I}(hs:H⊆S ∩ marks r (g y))(hc:H.card=178295):
  178295-d≤(H ∩ (S \ marks r (g z))).card:=by
 have hp:(H ∩ marks r (g z)).card≤(g z-g y).natDegree:=by
  apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero (sub_ne_zero.mpr hne)
   P1.node.injective.injOn
  intro i hi
  rw[Polynomial.eval_sub,(mem_filter.mp (mem_inter.mp hi).2).2,
   (mem_filter.mp (mem_inter.mp (hs (mem_inter.mp hi).1)).2).2,sub_self]
 have hh:=hp.trans ((Polynomial.natDegree_sub_le ..).trans (max_le (hg.degree _ hz) (hg.degree _ hy)))
 have he:H ∩ (S \ marks r (g z))=H \ marks r (g z):=by
  ext i
  simp only[mem_inter,mem_sdiff]
  exact⟨fun h=>⟨h.1,h.2.2⟩,fun h=>⟨h.1,(mem_inter.mp (hs h.1)).1,h.2⟩⟩
 rw[he]
 have:=card_sdiff_add_card_inter H (marks r (g z))
 omega
theorem active(hg:Packet r g t d)(hp:Present r g t S)(hd:d≤136304)(hs:u⊆t)
  (h:OnCurve x g u B G d)(hn:(sees x B u).Nonempty):
  ∃e,e+178295≤S.card∧ ∃z∈sees x B u, ∃q:Screen.Forms J,eval (x z) q≠0 ∧
   (∀(w:J→ℕ) m n,WeightCap w n B→(∀l≤d,WeightCap w (m+l*n) (G l)) →
    WeightCap w (price e m n) q) ∧
   ∀y∈sees x B u,g y≠g z→ q∈thick (x y) (level d):=by
 obtain⟨z,hz,hm⟩:=exists_max_image (sees x B u) (fun y=>(S \ marks r (g y)).card) hn
 have ht:∀y∈sees x B u,y∈t:=fun _ hy=>hs (mem_filter.mp hy).1
 have hh:∀y∈sees x B u,errors S (readErrors d r B G) (x y)=S \ marks r (g y):=
  fun y hy=>error_eq h hy (hg.degree y (ht y hy))
 have hmass:=hp _ (ht _ hz)
 obtain⟨H,hH,hc⟩:=exists_subset_card_eq hmass
 have he:(S \ marks r (g z)).card+178295≤S.card:=by
  have:=card_sdiff_add_card_inter S (marks r (g z))
  omega
 have hcount:(S \ marks r (g z)).card+d+(178295-d)≤S.card:=by omega
 have hsep:Disjoint H (errors S (readErrors d r B G) (x z)):=by
  rw[hh _ hz]
  exact disjoint_left.mpr fun _ hi hj=>(mem_sdiff.mp hj).2 (mem_inter.mp (hH hi)).2
 obtain⟨q,hq,hq',hq''⟩:=Window.cycle (c:=baseF ∘ r) (G:=G) (B:=B)
  shift_inj (fun i _=>shift_ne i)
  (congrArg Finset.card (hh z hz):(errors S (readErrors d r B G) (x z)).card =
   (S \ marks r (g z)).card)
  (mem_filter.mp hz).2 (by decide:0<178295) (Nat.sub_le 178295 d) hcount hc
  (hH.trans inter_subset_left) hsep
 refine⟨_,he,z,hz,q,hq,hq',?_⟩
 intro y hy hne
 unfold readErrors at hh
 refine hq'' (x y) (mem_filter.mp hy).2 ?_ ?_
 · rw[hh y hy]
   exact hm y hy
 rw[hh y hy]
 exact separate hg (ht y hy) (ht z hz) hne hH hc
theorem capture(hg:Packet r g t d)(hpres:Present r g t S)(hd:d≤136304)(hs:u⊆t)
  (h:OnCurve x g u B G d)(hn:(sees x B u).Nonempty)
  (hv:∀z, ∃y∈sees x B u,g y≠g z)
  (j:J)(hx:∀z,x z j=toGeneric (g z))
  (P:Ideal (Screen.Forms J))(hp:P.IsPrime)
  (hon:∀{q},q∈P→ ∀{z},z∈u→eval (x z) q=0):
  ∃e,e+178295≤S.card∧ ∃q:Screen.Forms J,q∉P∧(∀z∈u,q∈thick (x z) (level d)) ∧
   ∀(w:J→ℕ) m n,w j≤ m→ WeightCap w n B →
   (∀l≤d,WeightCap w (m+l*n) (G l))→ WeightCap w (priced d e m n) q:=by
 obtain⟨e,he,z,hz,q,hq,hw,hm⟩:=ChallisGrid7101.active hg hpres hd hs h hn
 let f:=(MvPolynomial.X j-C (x z j))*B
 refine⟨e,he,q*f^(level d), ?_, ?_, ?_⟩
 · intro ht'
   have hf:=hp.mem_of_pow_mem _ ((hp.mem_or_mem ht').resolve_left
    (fun hh=>hq (hon hh (mem_filter.mp hz).1)))
   obtain⟨y,hy,hy'⟩:=hv z
   have hyz:=hon hf (mem_filter.mp hy).1
   unfold f at hyz
   rw[map_mul,map_sub,eval_X,eval_C,hx,hx] at hyz
   exact hy' (injGeneric (sub_eq_zero.mp ((mul_eq_zero.mp hyz).resolve_right (mem_filter.mp hy).2)))
 · intro y hy
   by_cases hf:eval (x y) f=0
   · have hu:f∈thick (x y) 1:=by rw[thick_one,aeval_eq_eval,hf]
     exact Ideal.mul_mem_left _ _ (thick_pow (x y) _ (Ideal.pow_mem_pow hu _))
   have ht':eval (x y) B≠0:=
    fun hb=>hf (by unfold f;rw[map_mul,hb,mul_zero])
   have hne:g y≠g z:=
    fun hh=>hf (by unfold f;rw[map_mul,map_sub,eval_X,eval_C,hx,hx,hh,sub_self,zero_mul])
   exact Ideal.mul_mem_right _ _ (hm y (mem_filter.mpr ⟨hy,ht'⟩) hne)
 intro w m n hj hb hG
 have hl:WeightCap w m (MvPolynomial.X j-C (x z j)):=
  ((WeightCap.var (w:=w) _).mono hj).sub ((WeightCap.const _).mono (Nat.zero_le _))
 exact(hw w m n hb hG).mul ((hl.mul hb).pow _)
end
section
open Sail
variable{V:Cloud g t}{i:Sail.J}{p:Series}
end
end Koala73.Slices.Orbit.Sail.ChallisGrid7101
end
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
open Twin
variable{u:Words}{f g:Decoders}{s t:Finset K}
variable{w:K}{J:Finset I}
namespace Sail.ChallisGrid7101
local instance (priority:=high):DecidableEq I:=Classical.typeDecidableEq _
end Sail.ChallisGrid7101
end Koala73.Slices.Orbit
end
end
/- HemlockGrid71 -/
section
noncomputable section
namespace Koala73.Slices.Orbit.Sail.Hemlock7101
open Finset Koala73.Trim
theorem load_cost:width 77 242 (count 77 185)=18068114:=by
 have hh:=charged (W:=77) (B:=242) (m:=185)
 rw[show tally 77 (debit 77 242 185)=36136228 by decide+kernel] at hh
 omega
theorem zero_degree:width 77 242 (supply (185*178295) 0)=10522755034220:=by
 have hh:=earned (E:=185*178295) (d:=0) (by decide:77≤242) (by decide)
 rw[show tally 77 (credit 242 (185*178295) 0)=21045510068440 by decide+kernel] at hh
 omega
theorem one_degree:width 77 242 (supply (185*178295) 1)=10522710494400:=by
 have hh:=earned (E:=185*178295) (d:=1) (by decide:77≤242) (by decide)
 rw[show tally 77 (credit 242 (185*178295) 1)=21045420988800 by decide+kernel] at hh
 omega
theorem slope_cost(d:ℕ):
  10522755034220≤width 77 242 (supply (185*178295) d)+d*44539820:=by
 have hstep (i b c:ℕ) (hi:i+b+c≤185*178295):
   supply (185*178295) 0 i b c+d*supply (185*178295) 1 i b c ≤
    supply (185*178295) d i b c+d*supply (185*178295) 0 i b c:=by
  unfold supply
  rw[zero_mul,Nat.sub_zero,one_mul,Nat.mul_sub]
  have:=Nat.mul_le_mul_left d (by omega:i+b+c≤185*178295+(b+2*c))
  omega
 have hh:width 77 242 (supply (185*178295) 0)+d*width 77 242 (supply (185*178295) 1) ≤
   width 77 242 (supply (185*178295) d)+d*width 77 242 (supply (185*178295) 0):=by
  simp only[width,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro c hc
  apply sum_le_sum
  intro b hb
  apply sum_le_sum
  intro i hi
  have:=mem_range.mp hc
  have:=mem_range.mp hb
  have:=mem_range.mp hi
  exact hstep i b c (by omega)
 rw[zero_degree,one_degree] at hh
 omega
theorem site_price{n d:ℕ}(hd:d≤135438)(hs:n+d≤382938):
  n*width 77 242 (count 77 185)<width 77 242 (supply (185*178295) d):=by
 rw[load_cost]
 have:=slope_cost d
 omega
end Koala73.Slices.Orbit.Sail.Hemlock7101
end
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Sail.Hemlock7101
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
local instance (priority:=high):DecidableEq I:=Classical.typeDecidableEq _
variable{r:I→K}{g:Decoders}{t u:Finset K}{d:ℕ}{S:Finset I}
open ChallisGrid7101 (Present)
section
open Sail
attribute [local irreducible] Trim.width Trim.count Trim.supply
theorem shortened(h:Packet r g t d)(hm:Present r g t S)
  (hd:127607≤d)(hu:d≤135438)(hs:S.card+d≤382938):
  ∃(V:Cloud g t), ∃i p,Regular V i p:=by
 let x: ↥S→K:=fun i=>P1.node i.val
 let y: ↥S→K:=fun i=>r i.val
 have hx:Function.Injective x:=fun i j h=>Subtype.ext (P1.node.injective h)
 obtain⟨p,hp,hc,hv⟩:=Trim.equation (m:=185) (n:=178295) (d:=d) (W:=77) (B:=242)
  x y hx (by omega) (by decide) (by decide)
  (by rw[Fintype.card_coe];exact site_price hu hs)
 have hh:=fee_simple hc
 have ht (z:K) (hz:z∈t):eval (jet g z) p=0:=by
  let H:Finset ↥S:=univ.filter fun i=>i.val∈marks r (g z)
  apply hv _ (h.degree z hz) H
  · have ha:S ∩ marks r (g z)⊆H.image Subtype.val:=by
     intro i hi
     obtain⟨hi,hj⟩:=mem_inter.mp hi
     exact mem_image.mpr ⟨⟨i,hi⟩,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩
    exact(hm z hz).trans ((card_le_card ha).trans card_image_le)
  intro i hi
  exact(mem_filter.mp (mem_filter.mp hi).2).2
 obtain⟨V⟩:=sample h hp hh ht
 have he:gen p∈V.locus:=by
  apply V.identity (hh.mapped toGeneric) (by decide)
  intro z hz
  rw[to_curve,ht z (V.sub hz),map_zero]
 exact⟨V,reduce V ((map_ne_zero_iff _ (MvPolynomial.map_injective _ injGeneric)).mpr hp)
  he hh _ le_rfl⟩
end
section
open Screen (OnCurve sees readErrors baseF shift_inj shift_ne)
open Koala73.Window (errors spanCost span_le)
theorem quote_ok{e:ℕ}(he:e+178295≤S.card)
  (hd:127607≤d)(hu:d≤135438)(hs:S.card+d≤382938):
  ChallisGrid7101.priced d e 18634 37268<Sail.budget*ChallisGrid7101.level d:=by
 have hr:3*(e+1)≤5*(178295-d):=by omega
 have ht:9*(e*e)+18*e+9≤25*ChallisGrid7101.level d:=by
  calc
   _=3*(e+1)*(3*(e+1)):=by ring
   _≤5*(178295-d)*(5*(178295-d)):=Nat.mul_le_mul hr hr
   _=25*ChallisGrid7101.level d:=by unfold ChallisGrid7101.level;ring
 have hh:=span_le e
 have hp:0<ChallisGrid7101.level d:=by
  unfold ChallisGrid7101.level
  exact Nat.mul_pos (by omega) (by omega)
 unfold ChallisGrid7101.priced ChallisGrid7101.price Sail.budget
 clear * - ht hh; omega
end
section
open Sail
variable{V:Cloud g t}{i:Sail.J}{p:Series}
theorem exclude(h:Regular V i p)(hg:Packet r g t d)(hp:Present r g t S)
  (hd:127607≤d)(hu:d≤135438)(hs:S.card+d≤382938):False:=by
 let G:=fun j=>reader h j j
 have hv:Screen.OnCurve (atJet g) g V.labels (gate i p) G d:=
  fun _ hz _ hj=>reader_apply h le_rfl (hj.trans_lt (by omega)) hz
 have hx (z:K):atJet g z 0=toGeneric (g z):=by
  change toGeneric (jet g z 0)=_
  rw[jet0]
 obtain⟨e,he,q,hn,hq,hw⟩:=ChallisGrid7101.capture hg hp (by omega) V.sub
  hv (has_live h) (varied h) 0 hx V.locus V.prime (fun hy _ hz=>V.on hy hz)
 have hc:Bound (ChallisGrid7101.priced d e 18634 37268) q:=by
  intro k
  exact hw (cost k) 18634 37268 (by unfold cost colour;split<;>simp[wt]) (gate_cost h k)
   (fun _ _=>reader_cost h le_rfl k)
 obtain⟨Q,hQ,hgQ⟩:=lift_cost hc V.c
 have hm:=V.dense.graph_mod V.one_lt V.large Q
 rw[hgQ] at hm
 have hpos:0<ChallisGrid7101.level d:=by
  unfold ChallisGrid7101.level
  exact Nat.mul_pos (by omega) (by omega)
 apply hn
 have hr:Q∈V.P:=by
  refine V.dense.impose_relative V.pay_pos hpos hm ?_ ?_
  · intro x hu'
    obtain⟨z,hz,y,rfl,hh⟩:=V.labelled x hu'
    change pull wt V.c q∈(thick (segPoint group y) (ChallisGrid7101.level d)).comap (lineLift group)
    refine seg_back_thick (b:=group) (x:=y) (n:=ChallisGrid7101.level d) (thick_pull wt V.c y ?_)
    rw[hh]
    exact hq z hz
  · exact_mod_cast hQ.trans_lt (quote_ok he hd hu hs)
 change lineLift group (pull wt V.c q)∈V.P
 simpa only[sub_sub_cancel] using V.P.sub_mem hr hm
theorem grid(hg:Packet r g t d)(hp:Present r g t S)
  (hd:127607≤d)(hu:d≤135438):382938<S.card+d:=by
 by_contra! hs
 obtain⟨V,i,p,h⟩:=shortened hg hp hd hu hs
 exact Hemlock7101.exclude h hg hp hd hu hs
end
end Koala73.Slices.Orbit.Sail.Hemlock7101
end
end
end
end
section
-- Query7109
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Koala7114
open ProximityPrize.Benchmark
open scoped NNReal
noncomputable section
def radius:ℝ≥0:=claimedRadius 182 569
theorem admissible:claimedRadius 182 569∈Set.Ioo (0:ℝ≥0) IRSProfile.minRelativeDistance:=by
 constructor<;>norm_num[claimedRadius,IRSProfile.minRelativeDistance]
theorem threshold{s:ℕ}(h:262144*(1-(radius:ℝ))≤ s):178295≤ s:=by
 have strict:(178294:ℝ)<262144*(1-(radius:ℝ)):=by
  norm_num[radius,claimedRadius]
 exact(show 178294<s by exact_mod_cast strict.trans_le h)
theorem power:(387:ℕ)^12800*2^7118≤569^12800:=by decide+kernel
theorem query_score:(1-radius)^IRSProfile.repetitions≤claimedError 7118:=by
 have small:radius≤1:=by
  unfold radius claimedRadius
  exact(div_le_one (by positivity)).mpr (by norm_num)
 have diff:1-radius=(387:ℝ≥0)/569:=by
  apply NNReal.coe_injective
  rw[NNReal.coe_sub small]
  norm_num[radius,claimedRadius]
 have h:(0:ℝ)<((100:ℕ):ℝ):=by norm_num
 apply(NNReal.rpow_le_rpow_iff h).mp
 rw[claimedError, ←NNReal.rpow_mul,neg_mul,Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num),
   NNReal.rpow_neg,NNReal.rpow_natCast, ←one_div,diff]
 change (((387:ℝ≥0)/569)^(128:ℕ))^(100:ℝ)≤_
 rw[show(100:ℝ)=((100:ℕ):ℝ) by norm_num,NNReal.rpow_natCast, ←pow_mul,
   div_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
 have hp:=Nat.cast_le (α:=ℝ≥0) |>.mpr power
 rw[Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,
  Nat.cast_ofNat,Nat.cast_ofNat,Nat.cast_ofNat] at hp
 exact hp
end
end Koala7114
end
section
set_option Elab.async false
set_option linter.all false
set_option linter.unusedSectionVars false
section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option linter.constructorNameAsVariable false
/- Adapted from the Koala71 projection in Estuary001 of 39db4b51. -/
namespace Koala7101.Protocol
open Code CoreDefinitions LinearCode ToyProblem FrobeniusLocator ProximityPrize.Benchmark
open Sol1.OneCount Sol1.FiniteRowProjection
open scoped NNReal
noncomputable section
abbrev A:ℕ:=178295
abbrev I:=P1.I
abbrev K:=P1.K
abbrev Words:=P1.Words
def queryRadius:ℝ≥0:=Koala7114.radius
def radius:ℝ:=queryRadius
abbrev countBudget:ℕ:=274980728111395087
theorem threshold{s:ℕ}(h:(Fintype.card I:ℝ)*(1-radius)≤ s):A≤ s:=by
 rw[IRSProfile.card_index] at h
 exact Koala7114.threshold h
theorem query_score:(1-queryRadius)^IRSProfile.repetitions≤claimedError 7118:=
 Koala7114.query_score
private theorem close_agreement_ge(f w:I→ A16)(hd:(δᵣ(w,f):ℝ)≤radius):
  A≤agreementCard f w:=by
 classical
 have hpos:0<Fintype.card I:=by rw[IRSProfile.card_index];decide
 have hposR:(0:ℝ)<Fintype.card I:=by exact_mod_cast hpos
 have hradius:radius=1-((Fintype.card I:ℝ)*(1-radius))/Fintype.card I:=by
  rw[mul_comm,mul_div_cancel_right₀ _ hposR.ne']
  ring
 have hagree:=(Code.relHammingDist_le_one_sub_div_iff hpos).mp
  (show(δᵣ(w,f):ℝ)≤1-((Fintype.card I:ℝ)*(1-radius))/Fintype.card I by
   rwa[←hradius])
 have hcard:Code.agree f w≤agreementCard f w:=by
  unfold Code.agree agreementCard
  apply Finset.card_le_card
  intro i hi
  simp only[Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
  exact hi
 exact(threshold hagree).trans hcard
def nativeBadSlopes(U:Sol1.C64.NativePair):Finset K:=by
 classical
 exact Finset.univ.filter fun γ=>IsMCA (AffineLineGenerator K) IRSProfile.code γ U radius
theorem bad_mark{u:Words}{γ:K}
  (hγ:IsMCA (AffineLineGenerator K) IRSProfile.baseCode γ u radius):
  Nonempty (P1.BadMarkAt A u γ):=by
 let:NeZero P1.k:=⟨by decide⟩
 obtain⟨S,hS,⟨P,hP,he⟩,hn⟩:=
  Principal.isMCA_implies_badSlope P1.node u P1.k A radius (fun _ h=>threshold h) γ hγ
 exact⟨⟨S,P,hS,hP,he,hn⟩⟩
def MarkBound(cap:ℕ):Prop:=
 ∀(u:Words) (Γ:Finset K),(∀γ∈Γ,Nonempty (P1.BadMarkAt A u γ))→Γ.card≤cap
private theorem native_cap{cap:ℕ}(room:cap+1≤Fintype.card K)
  (bound:MarkBound cap)(U:Sol1.C64.NativePair):(nativeBadSlopes U).card≤cap:=by
 classical
 apply Sol1.C64.restricted_interleaved_card_le IRSProfile.baseCode (⊤ : ModuleCode I K K)
  radius cap room (fun u _ Γ hΓ=>bound u Γ (fun γ hγ=>bad_mark (hΓ γ hγ)))
  U (by simp) (nativeBadSlopes U)
 intro γ hγ
 change γ∈Finset.univ.filter (fun z=>IsMCA (AffineLineGenerator K) IRSProfile.code z U radius) at hγ
 simp only[Finset.mem_filter,Finset.mem_univ,true_and] at hγ
 rw[Sol1.C64.native_code_eq] at hγ
 exact hγ
private theorem mca_bound{cap:ℕ}(room:cap+1≤Fintype.card K)
  (bound:MarkBound cap):
  mcaError (AffineLineGenerator K) IRSProfile.code radius ≤
   (cap:ENNReal)/(Fintype.card K:ENNReal):=by
 classical
 refine iSup_le fun U=> ?_
 rw[SampleableType.prEvent_uniformSample_eq_ofReal]
 change ENNReal.ofReal (((nativeBadSlopes U).card:ℝ)/Fintype.card K)≤_
 calc
  _≤ENNReal.ofReal ((cap:ℝ)/Fintype.card K):=by
   apply ENNReal.ofReal_le_ofReal
   exact div_le_div_of_nonneg_right (by exact_mod_cast native_cap room bound U) (by positivity)
  _=_:=by
   rw[ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]
theorem claim_of_list_and_marks{lCap mCap:ℕ}
  (budget:mCap+lCap≤countBudget)
  (hList:CJ0.ScalarList A lCap)(hMarks:MarkBound mCap):
  ProtocolClaim 7118 182 569:=by
 have scalarRoom:mCap+1≤Fintype.card K:=by
  rw[Sol1.C64.native_field_card]
  have h:mCap≤countBudget:=by omega
  exact(Nat.add_le_add_right h 1).trans (by decide+kernel)
 have listRoom:(lCap+1)^2≤Fintype.card K:=by
  rw[Sol1.C64.native_field_card]
  have h:lCap≤countBudget:=by omega
  exact(pow_le_pow_left' (Nat.add_le_add_right h 1) 2).trans (by decide+kernel)
 have fieldBudget:(mCap+lCap)*2^128≤Fintype.card K:=by
  rw[Sol1.C64.native_field_card]
  exact(Nat.mul_le_mul_right _ budget).trans (by decide+kernel)
 have hNat:=ENat.toNat_le_of_le_natCast (CJ0.squared_lambda_le hList listRoom radius close_agreement_ge)
 have hL:((Code.Lambda (squaredCode:Set (I→ A16)) radius).toNat:ENNReal) /
   (Fintype.card K:ENNReal)≤(lCap:ENNReal)/Fintype.card K:=
  ENNReal.div_le_div_right (by exact_mod_cast hNat) _
 have hreal:((mCap+lCap:ℕ):ℝ)/Fintype.card K≤(1:ℝ)/2^128:=by
  apply(div_le_div_iff₀ (by positivity) (by positivity)).2
  norm_num only[one_mul]
  exact_mod_cast fieldBudget
 have hENN:((mCap+lCap:ℕ):ENNReal)/Fintype.card K≤(1:ENNReal)/2^128:=by
  have h:=ENNReal.ofReal_le_ofReal hreal
  rw[ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_natCast,
   ENNReal.ofReal_natCast,ENNReal.ofReal_div_of_pos (by positivity)] at h
  simpa using h
 refine⟨?_, ?_,query_score⟩
 · exact Koala7114.admissible
 · change ToyProblem.certifiedGammaError IRSProfile.code queryRadius≤reductionTarget
   rw[←ENNReal.coe_le_coe,ToyProblem.coe_certifiedGammaError]
   calc
    _≤(mCap:ENNReal)/Fintype.card K+(lCap:ENNReal)/Fintype.card K:=
     add_le_add (mca_bound scalarRoom hMarks) hL
    _=((mCap+lCap:ℕ):ENNReal)/Fintype.card K:=by
     rw[←ENNReal.add_div,Nat.cast_add]
    _≤(1:ENNReal)/2^128:=hENN
    _=(reductionTarget:ENNReal):=by norm_num[reductionTarget,ProximityGap.prizeThreshold]
/-- The two remaining combinatorial estimates for the 71.11 profile. -/
theorem frontier
  (hl:CJ0.ScalarList 178295 9999999999999999)
  (hm:MarkBound 264980728111395088):
  ProtocolClaim 7118 182 569:=
 claim_of_list_and_marks (by decide+kernel) hl hm
end
end Koala7101.Protocol
end
end
section
set_option Elab.async false
set_option linter.all false
set_option linter.unusedSectionVars false
/- Adapted from the slope argument in Estuary001, 026, 027 and 029 at 39db4b51. -/
/- Slices71 -/
section
set_option autoImplicit false
section
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
namespace Koala7101.Slices
open Polynomial ProximityPrize.Benchmark FrobeniusLocator Koala7101.Protocol
noncomputable section
open scoped Classical
abbrev Decoders:=K→ Polynomial K
def err(u:Words)(f:Decoders)(a:K)(i:I):K:=
 eval (P1.node i) (f a)-(u 0 i+a*u 1 i)
def zeros(u:Words)(f:Decoders)(a:K):Finset I:=
 Finset.univ.filter fun i=>err u f a i=0
structure Family(u:Words) (f:Decoders) (s:Finset K):Prop where
 deg:∀a∈s,(f a).degree<(P1.k:WithBot ℕ)
 mass:∀a∈s,A≤(zeros u f a).card
 bad:∀a∈s, ¬ (ExtendsOn P1.node (u 0) P1.k (zeros u f a) ∧
           ExtendsOn P1.node (u 1) P1.k (zeros u f a))
variable{u:Words}{f:Decoders}{s t:Finset K}
theorem family_of_marks(u:Words)(s:Finset K)
  (h:∀a∈s,Nonempty (P1.BadMarkAt A u a)):
  ∃f,Family u f s:=by
 let f:Decoders:=fun a=>if ha:a∈s then (h a ha).some.decoder else 0
 have hsub (a:K) (ha:a∈s):(h a ha).some.support⊆zeros u f a:=by
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,sub_eq_zero.mpr (by
   dsimp[f];rw[dite_eq_left ha];exact(h a ha).some.hits i hi)⟩
 refine⟨f, ?_,fun a ha=>(h a ha).some.agreement.trans (Finset.card_le_card (hsub a ha)), ?_⟩
 · intro a ha
   dsimp[f]
   rw[dite_eq_left ha]
   exact(h a ha).some.degree
 · rintro a ha ⟨⟨p,hp,ep⟩,⟨q,hq,eq⟩⟩
   exact(h a ha).some.nonjoint ⟨⟨p,hp,fun i hi=>ep i (hsub a ha hi)⟩,
    ⟨q,hq,fun i hi=>eq i (hsub a ha hi)⟩⟩
end
end Koala7101.Slices
end
section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable{u:Words}{f g h:Decoders}{s t:Finset K}{a b n:ℕ}
open Twin
variable{P Q R:Form3}{z:K}{i:I}
variable{E:Type} [CommRing E]
open Koala73.Square
theorem noh1{m n:ℕ}(hs:173500000000000000≤ m)(hj:n≤83849):
  8+p*8+n*(1+p*1)≤ m-173316889118321015:=
 le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _)
   ((show 8+p*8+83849*(1+p*1)≤173500000000000000-173316889118321015 by decide+kernel).trans
    (Nat.sub_le_sub_right hs 173316889118321015))
end Koala73.Slices.Orbit
end
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable{u:Words}{f g h:Decoders}{s t:Finset K}{a b n:ℕ}
open Twin
variable{P Q R:Form3}{z:K}{i:I}
variable{E:Type} [CommRing E]
open Koala73.Square
theorem noh2(h₀:Koala7101.Slices.Family u f s)(hsize:173500000000000000≤ s.card):
  ∃t⊆s, ∃P Q R,173316889118321015≤t.card∧Marked u f t P Q R:=by
 have h:Family u f s:=
  ⟨h₀.deg,fun z hz=>(show 176547≤178295 by decide).trans (h₀.mass z hz),h₀.bad⟩
 obtain⟨e,he,hcard⟩:=Finset.exists_subset_card_eq
  (show criticalSize≤ s.card from le_trans Dp hsize)
 have hh:Critical u f e:=critical_of_size (h.sub he) hcard
 obtain⟨G,P,Q,R,hg,hg',hr,he⟩:=Twin.nw8K hh h
 have hbase:=nB6y (le_trans Dp hsize)
 obtain⟨v,hvsub,hv,h₁⟩:=ne8s (b:=133021931750570104) (n:=8+p*8) h hg hg' hr he univ (fun i _↦mem_univ i)
  hbase le_rfl (fun i↦hr.cost u i s)
 obtain⟨z,hz⟩:=card_pos.mp (lt_of_lt_of_le Dp hv)
 let J:=univ \ zeros u f z
 have hj:J.card≤83849:=by
  unfold J
  rw[card_sdiff_of_subset (subset_univ _),card_univ,IRSProfile.card_index]
  have hv:178295≤(zeros u f z).card:=h₀.mass z (hvsub hz)
  exact(Nat.sub_le_sub_left hv 262144).trans (by decide+kernel)
 have hs (i:I) (hi:defect u P Q R i≠0):i∈J:=
  mem_sdiff.mpr ⟨mem_univ _,fun hm↦hi (h₁.marked z hz i hm)⟩
 have hb:=noh1 hsize hj
 obtain⟨t,ht,hm,hm'⟩:=ne8s (b:=173316889118321015) (n:=1+p*1) h hg hg' hr he J hs hb Dp
  (fun i↦precise_cost h₁ i s)
 exact⟨t,ht,P,Q,R,hm,hm'⟩
end Koala73.Slices.Orbit
end
end
section
set_option maxHeartbeats 1800000
/- HemlockLarge71 -/
section
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Hemlock7101
open Geometry Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p)
open scoped Classical
open Twin Koala73.Polar Chord
local instance (priority:=high):DecidableEq I:=Classical.typeDecidableEq _
variable{g F:Decoders}{t:Finset K}{a:ℕ}
variable{w:K}{B V:Polynomial K}{r:I→K}{S:Finset I}
theorem restrict_works{P:Post K}{c:ℕ}{Y₀:Finset K}
  (h:Works P c arena t g)(hy:Y₀⊆arena):Works P c Y₀ t g:=by
 have hw:nodes Y₀∣nodes arena:=prod_dvd_prod_of_subset _ _ _ hy
 exact⟨h.nonzero,h.free.of_isCoprime_of_dvd_right hw,h.first,h.second,h.clean,h.residue⟩
theorem on_grid(h:Chord r g t B V F a w)
  (hp:∀z∈t,178295≤(S ∩ marks r (g z)).card)
  {Y₀ L:Finset K}(hy:S.image (P1.node:I→K)⊆Y₀)(hl:L⊆t):
  ∃U:Polynomial K,Instance Y₀ U g L 178295 (131071+B.natDegree-a):=by
 let U:=Lagrange.interpolate univ (P1.node:I→K) r
 refine⟨U,h.inj.mono hl,fun z hz=>h.degree z (hl hz),?_⟩
 intro z hz
 let T:=S ∩ marks r (g z)
 refine⟨T.image (P1.node:I→K),(image_mono _ (show T⊆S from inter_subset_left)).trans hy,?_,?_⟩
 · rw[card_image_of_injective _ P1.node.injective]
   exact hp z (hl hz)
 intro x hx
 obtain⟨j,hj,rfl⟩:=mem_image.mp hx
 exact(mem_filter.mp (mem_inter.mp hj).2).2.trans
  (Lagrange.eval_interpolate_at_node r P1.node.injective.injOn (mem_univ _)).symm
theorem large_pole{e:ℕ}(h:Chord r g t B V F a w)
  (ht:173268438984718289≤t.card)
  (hp:∀z∈t,178295≤(S ∩ marks r (g z)).card)
  (hb:4368≤B.natDegree)(hb':B.natDegree+a≤15091)
  (hd:127607≤131071+B.natDegree-a)
  (he:e=0)
  (hs:S.card≤247500+a+e):False:=by
 have hi:S.image (P1.node:I→K)⊆arena:=image_mono _ (subset_univ S)
 have hn:247500+a+e≤arena.card:=by rw[size_arena];omega
 obtain⟨Y₀,hy,hy',hc⟩:=exists_subsuperset_card_eq hi (card_image_le.trans hs) hn
 obtain⟨L,hl,hcard⟩:=exists_subset_card_eq ht
 obtain⟨U,hU⟩:=on_grid h hp hy hl
 obtain⟨H,q,hq⟩:=profile hb hb' hd he
 have hv:Fintype.card K=Box71.fieldSize73:=Sol1.C64.native_field_card
 have hD:(secondary B V F w).D.natDegree=(primary B V F w).D.natDegree:=
  turn_degree _
 have hT:L.Nonempty:=card_pos.mp (by omega)
 have hq':Pin71.Profile p (Fintype.card K) L.card Y₀.card
   (primary B V F w).D.natDegree 178295 (131071+B.natDegree-a)
   39 54 (39*178295+108*B.natDegree) H 600000000 q:=by
  rw[hv,hcard,hc]
  exact hq
 have hI:Pin71.Impossible K p:=Pin71.impossible
 exact hI hU (restrict_works (h.primary_works hl) hy')
  (restrict_works (h.secondary_works hl) hy') h.sep h.primary_fast h.secondary_fast
  hD (by decide:0<54) hT hq'
end Koala73.Slices.Orbit.Hemlock7101
end
end
section
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
open Twin
variable{u:Words}{f g:Decoders}{s t:Finset K}
variable{w:K}{J:Finset I}
/- HemlockFinal71 -/
section
namespace Hemlock7101
local instance (priority:=high):DecidableEq I:=Classical.typeDecidableEq _
theorem joint{r:I→K}{F:Decoders}{B V:Polynomial K}{a:ℕ}
  (h:Chord r g t B V F a w)(ht:173268438984718289≤t.card)
  (hm:∀z∈t,178295≤(zeros u f z).card)
  (hx:∀z∈t,zeros u f z⊆marks r (g z))
  (ho:∀z∈t,zeros u f z⊆univ \ J):
  J.card+a≤14643∧B.natDegree+a≤15091:=by
 have hb:=h.scale_joint (by omega)
 have hd:127607≤131071+B.natDegree-a:=by have:=h.price;omega
 have hp:Sail.ChallisGrid7101.Present r g t (univ \ J):=by
  intro z hz
  exact(hm z hz).trans (card_le_card (subset_inter (ho z hz) (hx z hz)))
 refine⟨?_,hb⟩
 by_contra! hj
 have hlen:(univ \ J).card≤247500+a+0:=by
  rw[card_sdiff_of_subset (subset_univ _),card_univ,IRSProfile.card_index]
  omega
 by_cases hbig:4368≤B.natDegree
 · exact large_pole (S:=univ \ J) h ht hp hbig hb hd rfl hlen
 have ht':=Sail.Hemlock7101.grid h.toPacket hp hd (by omega)
 omega
end Hemlock7101
end
/- MereSlope71 -/
section
namespace Hemlock7101
local instance (priority:=high) mereDecidableI:DecidableEq I:=Classical.typeDecidableEq _
theorem mere_pass(hf:Koala7101.Slices.Family u f s)
  (hsize:264980728111395089≤ s.card):
  ∃S⊆s, ∃P Q R,Marked u f S P Q R ∧
   ∃U⊆S,264940000000000000≤U.card∧ ∀z∈U,Clear P Q z:=by
 obtain⟨s',hs',P,Q,R,hm,h₁⟩:=noh2 hf (by omega)
 obtain⟨t,ht,ht',hc⟩:=nog9 h₁ hm
 obtain⟨w,hw⟩:=card_pos.mp (lt_of_lt_of_le Dp ht')
 let T:Tower u f s' t P Q R w:=
  ⟨h₁,ht,le_trans Dp ht',hc,hw,fun z hz=>
   (common_denom h₁ (ht hz) (hc z hz) (fun c=>divide h₁ (ht hz) (hc z hz) c w)).some⟩
 obtain⟨T'⟩:=descend T
 obtain⟨C₁⟩:=conductor T'
 obtain⟨G,H⟩:=Kernel.minimum C₁
 obtain⟨D,hD⟩:=G.basis
 obtain⟨r,g,hp,he,hh⟩:=G.fixed_list_full hD
 have hch:=G.chord H hD hp he
 let J:=univ.filter fun i:I=>defect u P Q R i≠0
 have hJ (i:I) (h:defect u P Q R i≠0):i∈J:=mem_filter.mpr ⟨mem_univ _,h⟩
 have ho (z:K) (hz:z∈t):zeros u f z⊆univ \ J:=by
  intro i hi
  exact mem_sdiff.mpr ⟨mem_univ _,fun h=>(mem_filter.mp h).2 (h₁.marked z (ht hz) i hi)⟩
 obtain⟨hj,hb⟩:=joint hch ht' (fun z hz=>hf.mass z (hs' (ht hz))) hh ho
 have hwidth:=G.toll_floor D
 have hj':J.card+widthPair P Q≤33699:=by
  rw[width_eq h₁]
  omega
 have h:Family u f s:=
  ⟨hf.deg,fun z hz=>(show 176547≤178295 by decide).trans (hf.mass z hz),hf.bad⟩
 obtain⟨S,hS,hcard,hmark⟩:=Challis71.restore_marked h₁ h (by omega) hJ hj'
 obtain⟨U,hU,hcost,hgood⟩:=Challis71.clear_cost G S
 refine⟨S,hS,P,Q,R,hmark,U,hU,?_,hgood⟩
 have h₀:J.card+(degreeOf 0 P-G.B.natDegree)≤14643:=by omega
 rw[show 1+p*1=2130706434 by decide+kernel] at hcard hcost
 clear * - hsize hj hb hcard hcost h₀; omega
end Hemlock7101
theorem nqD4(h:Koala7101.Slices.Family u f s)
  (hsize:264980728111395089≤ s.card):
  ∃r g t B V F a w,Chord r g t B V F a w∧264940000000000000≤t.card ∧
   ∀z∈t,178295≤(marks r (g z)).card:=by
 obtain⟨s',hs',P,Q,R,h₁,t,ht,ht',hc⟩:=Hemlock7101.mere_pass h hsize
 obtain⟨w,hw⟩:=card_pos.mp (lt_of_lt_of_le Dp ht')
 let T:Tower u f s' t P Q R w:=
  ⟨h₁,ht,le_trans Dp ht',hc,hw,fun z hz=>
   (common_denom h₁ (ht hz) (hc z hz) (fun c=>divide h₁ (ht hz) (hc z hz) c w)).some⟩
 obtain⟨T'⟩:=descend T
 obtain⟨C₁⟩:=conductor T'
 obtain⟨G,H⟩:=Kernel.minimum C₁
 obtain⟨D,hD⟩:=G.basis
 obtain⟨r,g,hp,he,hh⟩:=G.fixed_list_full hD
 refine⟨_,_,_,_,_,_,_,_,G.chord H hD hp he,ht',fun z hz=> ?_⟩
 exact(h.mass z (hs' (ht hz))).trans (card_le_card (hh z hz))
end
end Koala73.Slices.Orbit
end
end
end
end
end
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section Upper7101
/- Full grid version of the quota estimate from Estuary007. -/
namespace Koala73.Polar.Full7101
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 22000
open Finset
def scan(u q:ℕ):Bool:=
 (List.range 45).all fun k=>(List.range (45-k)).all fun j=>
  decide (k*(k*262144+2*u*k+2*k*(30*178295-j*(131071-u))
   - k*k*(131071-u)-262144*Quota71.loss k (30-j))≤q)
theorem of_scan{u q:ℕ}(h:scan u q=true):
  Pin71.Quota 44 30 262144 u 178295 (131071-u) q:=by
 intro k j _ hkj
 have h₁:=List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
 exact of_decide_eq_true (List.all_eq_true.mp h₁ j (List.mem_range.mpr (by omega)))
theorem below{u q b a:ℕ}(hu:b+a≤u)
  (hc:Pin71.Quota 44 30 262144 u 178295 (131071-u) q):
  Pin71.Quota 44 30 262144 b 178295 (131071+b-a-2*b) q:=by
 have hb:b≤u:=by omega
 have hd:131071-u≤131071+b-a-2*b:=by omega
 intro k j hk hkj
 refine le_trans ?_ (hc k j hk hkj)
 apply Nat.mul_le_mul_left
 have h₁:=Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 hb)
 have h₂:=Nat.mul_le_mul_left (2*k)
  (Nat.sub_le_sub_left (Nat.mul_le_mul_left j hd) (30*178295))
 have h₃:=Nat.mul_le_mul_left (k*k) hd
 clear * - h₁ h₂ h₃; omega
theorem toll_c(n H:ℕ):toll 44 H n 30 0=465*n*(H+1):=by
 rw[toll_formula,mul_zero,add_zero,show(∑i:Fin 30,(30-i.val))=465 by decide+kernel]
theorem toll_p(b H p:ℕ)(h:44*p≤H):
  feeFast 44 H b 44 p=990*b*(H+1)+15180*b*p:=
 fast_exact (t:=14190) h Kq Kq Kq
theorem supply_lower(E d H:ℕ):
  45*E*(H+1)≤ supply 44 E d H+990*d*(H+1):=
 supply_floor (M:=44) Kq E d H
theorem room_enough(b a H:ℕ)
  (hh:44*2130706433≤H)
  (hc:465*262144*(H+1)+(990*b*(H+1)+15180*b*1+
    (990*b*(H+1)+15180*b*2130706433))+990*(131071+b-a)*(H+1) <
    45*(30*178295+2*44*b)*(H+1)):
  fastSpace 44 (30*178295+2*44*b) (131071+b-a) H 262144 30 b 44 1 b 2130706433:=by
 rw[fastSpace,toll_c,toll_p b H 1 (by omega),toll_p b H _ hh]
 exact Nat.add_lt_add_iff_right.mp (hc.trans_le (supply_lower ..))
theorem nA9X:Pin71.Quota 44 30 262144 11346 178295 (131071-11346) 1666131357:=
 of_scan Kq
theorem nA9Y:Pin71.Quota 44 30 262144 11422 178295 (131071-11422) 1670848905:=
 of_scan Kq
theorem scan15091:Pin71.Quota 44 30 262144 15091 178295 (131071-15091) 1899376136:=
 of_scan Kq
theorem covers{b a:ℕ}(hl:11346≤b+a)(hu:b+a≤15091):
  ∃H q,Pin71.Profile 2130706433 Box71.fieldSize73 250220000000000000 262144 b 178295
   (131071+b-a) 30 44 (30*178295+2*44*b) H 500000000 q:=by
 by_cases case11423:11423≤b+a
 · refine⟨1057492586023,1899376136,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,
    ?_,?_,by decide,?_,?_,below (by omega) scan15091,by decide,?_,?_,?_,?_⟩ <;>
    (try simp only[Box71.fieldSize73])<;>omega
 by_cases case11347:11347≤b+a
 · refine⟨1339123252073,1670848905,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,
    ?_,?_,by decide,?_,?_,below (by omega) nA9Y,by decide,?_,?_,?_,?_⟩ <;>
    (try simp only[Box71.fieldSize73])<;>omega
 refine⟨1345759295090,1666131357,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,
   ?_,?_,by decide,?_,?_,below (by omega) nA9X,by decide,?_,?_,?_,?_⟩ <;>
   (try simp only[Box71.fieldSize73])<;>omega
end Koala73.Polar.Full7101
end Upper7101
section Reduction7101
/- Reduction of the 71.11 target to a scalar estimate and the remaining chord range. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p)
open scoped Classical
open Twin Koala73.Polar Chord
namespace Hemlock7101
local instance (priority:=high):DecidableEq I:=Classical.typeDecidableEq _
variable{g F:Decoders}{t:Finset K}{a:ℕ}
variable{w:K}{B V:Polynomial K}{r:I→K}
theorem upper(h:Chord r g t B V F a w)
  (ht:250220000000000000≤t.card)
  (hm:∀z∈t,178295≤(marks r (g z)).card):
  B.natDegree+a≤11345:=by
 by_contra! hbig
 obtain⟨H,q,hq⟩:=Full7101.covers (by omega) (h.scale_joint (by omega))
 obtain⟨L,hl,hcard⟩:=exists_subset_card_eq ht
 have hp:∀z∈t,178295≤(univ ∩ marks r (g z)).card:=by simpa using hm
 obtain⟨U,hU⟩:=on_grid h hp (Y₀:=arena) (by exact Subset.rfl) hl
 have hv:Fintype.card K=Box71.fieldSize73:=Sol1.C64.native_field_card
 have hD:(secondary B V F w).D.natDegree=(primary B V F w).D.natDegree:=
  turn_degree _
 have hT:L.Nonempty:=card_pos.mp (by omega)
 have hc:Pin71.Profile p (Fintype.card K) L.card arena.card
   (primary B V F w).D.natDegree 178295 (131071+B.natDegree-a)
   30 44 (30*178295+2*44*B.natDegree) H 500000000 q:=by
  rw[hv,hcard,size_arena]
  exact hq
 have hI:Pin71.Impossible K p:=Pin71.impossible
 exact hI hU (h.primary_works hl) (h.secondary_works hl) h.sep h.primary_fast h.secondary_fast
  hD (by decide:0<44) hT hc
theorem positive(hl:CJ0.ScalarList 178295 9999999999999999)
  (h:Chord r g t B V F a w)(ht:250220000000000000≤t.card)
  (hm:∀z∈t,178295≤(marks r (g z)).card):
  a<B.natDegree:=by
 by_contra! he
 obtain⟨hf,hs⟩:=hl r
 have hi:t.image g⊆hf.toFinset:=by
  intro f hmem
  obtain⟨z,hz,rfl⟩:=mem_image.mp hmem
  refine hf.mem_toFinset.mpr ⟨?_,hm z hz⟩
  have hd:(g z).natDegree<131072:=by have:=h.degree z hz;omega
  exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hd)
 have hc:=card_le_card hi
 rw[card_image_of_injOn h.inj, ←Set.ncard_eq_toFinset_card _ hf] at hc
 omega
def Exclusion:Prop:=
 ∀(r:I→K) (g:Decoders) (t:Finset K) (B V:Polynomial K) (F:Decoders)
  (a:ℕ)(w:K),Chord r g t B V F a w→264940000000000000≤t.card →
  (∀z∈t,178295≤(marks r (g z)).card) →
  a<B.natDegree→B.natDegree+a≤11345→False
theorem reduction(hl:CJ0.ScalarList 178295 9999999999999999)
  (hc:Exclusion):ProtocolClaim 7118 182 569:=by
 apply Koala7101.Protocol.frontier hl
 intro u s hs
 by_contra! hcard
 obtain⟨f,hf⟩:=Koala7101.Slices.family_of_marks u s hs
 obtain⟨r,g,t,B,V,F,a,w,h,ht,hm⟩:=nqD4 hf hcard
 exact hc r g t B V F a w h ht hm (positive hl h (by omega) hm) (upper h (by omega) hm)
end Hemlock7101
end Koala73.Slices.Orbit
end
end Reduction7101
end
section
set_option Elab.async false
set_option linter.all false
/- Adapted from eylonyogev’s 71.00 proof for the 178295 agreement threshold. -/
set_option linter.unusedSectionVars false
section
set_option autoImplicit false
section
set_option maxHeartbeats 900000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Paired7101
open Polynomial Koala73.Protocol
open scoped Classical
variable{r:I→K}{g F:Decoders}{t:Finset K}{B V:Polynomial K}{a b c:ℕ}{w:K}
theorem primitive(U W:Polynomial K)(hn:U≠0):
  ∃R A D:Polynomial K,IsCoprime A D∧U=R*A∧W=R*D ∧
  R.natDegree+P0.amplitudeDegree A D=P0.amplitudeDegree U W:=by
 obtain⟨A,ha⟩:=gcd_dvd_left U W
 obtain⟨D,hd⟩:=gcd_dvd_right U W
 have hr:gcd U W≠0:=left_ne_zero_of_mul (ha ▸ hn:gcd U W*A≠0)
 have hA:A≠0:=right_ne_zero_of_mul (ha ▸ hn:gcd U W*A≠0)
 obtain⟨x,y,h⟩:=exists_gcd_eq_mul_add_mul U W
 refine⟨gcd U W,A,D,⟨x,y,?_⟩,ha,hd,?_⟩
 · apply mul_left_cancel₀ hr
   calc
    _=(gcd U W*A)*x+(gcd U W*D)*y:=by ring
    _=gcd U W*1:=by rw[←ha,←hd,←h,mul_one]
 unfold P0.amplitudeDegree
 have he:U.natDegree=(gcd U W).natDegree+A.natDegree:=
  (congrArg natDegree ha).trans (natDegree_mul hr hA)
 by_cases hD:D=0
 · have hW:W=0:=hd.trans (by rw[hD,mul_zero])
   rw[he,hD,natDegree_zero,max_eq_left (Nat.zero_le _)]
   exact(max_eq_left (by rw[hW,natDegree_zero];omega)).symm
 have he':W.natDegree=(gcd U W).natDegree+D.natDegree:=
  (congrArg natDegree hd).trans (natDegree_mul hr hD)
 clear * - he he'; omega
variable(h:Chord r g t B V F a w)
include h
theorem amplitude:
  ∃R A D:Polynomial K,IsCoprime A D∧F w=R*A∧F 1-F 0=R*D ∧
   R.natDegree+P0.amplitudeDegree A D=a:=by
 have hn:F w≠0:=fun he=>h.safe _ h.anchor 0 (by rw[he,eval_zero])
 obtain⟨z,hz,hz'⟩:∃z∈t,z≠w:=by
  by_contra! hh
  have ht:=Finset.card_le_one.mpr (show ∀x∈t, ∀y∈t,x=y from
   fun x hx y hy=>(hh _ hx).trans (hh _ hy).symm)
  have:=h.large
  omega
 have he:C (z-w)*(F 1-F 0)=F z-F w:=by
  rw[h.affine z,h.affine w,map_sub]
  ring
 have hw:=natDegree_sub_le (F z) (F w)
 rw[←he,natDegree_C_mul (sub_ne_zero.mpr hz'),h.height _ hz,h.height _ h.anchor,max_self] at hw
 have hq:P0.amplitudeDegree (F w) (F 1-F 0)=a:=by
  rw[P0.amplitudeDegree,h.height _ h.anchor,max_eq_left hw]
 rw[←hq]
 exact primitive _ _ hn
end Koala73.Slices.Orbit.Paired7101
end
end
/- DualModel71 -/
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Paired7101
open Polynomial Koala73.Protocol
open scoped Classical
variable{r:I→K}{g F:Decoders}{t:Finset K}{B V:Polynomial K}{a b c:ℕ}{w:K}
structure Realizes(r:I→K) (B V:Polynomial K) (F:Decoders) (a:ℕ) (w:K)
  {u:Words}(M:P1.ModelAt 11345 u ∅):Prop where
 start:M.shift=w
 plane₀:M.pencil₀=0
 plane₁:M.pencil₁=0
 word:M.word=r
 norm:M.E=normalize B
 residue:M.Q+M.E*(V/M.E)=V
 amplitude:∀z,M.factor*M.amplitude z=F z
 fee:M.factor.natDegree+P0.amplitudeDegree M.A₀ M.A₁=a
theorem model(h:Chord r g t B V F a w)(hb:B.natDegree+a≤11345):
  ∃(u:Words) (M:P1.ModelAt 11345 u ∅),Realizes r B V F a w M:=by
 obtain⟨R,A,D,hcop,hA,hD,hfee⟩:=amplitude h
 let E:=normalize B
 let Q:=V%E
 have hn:E.Monic:=monic_normalize h.nonzero
 have hd:E∣B:=normalize_dvd_iff.mpr (dvd_refl B)
 have he:NoSites E:=fun i hi=>h.sites i (eval_eq_zero_of_dvd_of_eval_eq_zero hd hi)
 have hR:R∣F w:=⟨A,hA⟩
 have hr:NoSites R:=fun i hi=>h.safe _ h.anchor i (eval_eq_zero_of_dvd_of_eval_eq_zero hR hi)
 have hf:=(h.clean w h.anchor).of_isCoprime_of_dvd_left hd
 have hq:IsCoprime Q E:=by
  have hv:=h.slope.symm.of_isCoprime_of_dvd_right hd
  rw[←EuclideanDomain.mod_add_div V E] at hv
  exact hv.of_add_mul_left_left
 let u₁ (i:I):=(Q.eval (P1.node i)+R.eval (P1.node i)*D.eval (P1.node i)*r i) /
  E.eval (P1.node i)
 let u₀ (i:I):=(R.eval (P1.node i)*A.eval (P1.node i)*r i)/E.eval (P1.node i)-w*u₁ i
 let u:Words:= ![u₀,u₁]
 have h₀:∀i,E.eval (P1.node i)*(u 0 i+w*u 1 i-(0:Polynomial K).eval (P1.node i)) =
   R.eval (P1.node i)*A.eval (P1.node i)*r i:=by
  intro i
  change _*(u₀ i+w*u₁ i-_)=_
  rw[eval_zero,sub_zero]
  unfold u₀
  rw[sub_add_cancel,mul_div_cancel₀ _ (he i)]
 have h₁:∀i,E.eval (P1.node i)*(u 1 i-(0:Polynomial K).eval (P1.node i)) =
   Q.eval (P1.node i)+R.eval (P1.node i)*D.eval (P1.node i)*r i:=by
  intro i
  change _*(u₁ i-_)=_
  rw[eval_zero,sub_zero]
  exact mul_div_cancel₀ _ (he i)
 have hE:E.natDegree=B.natDegree:=natDegree_normalize
 let M:P1.ModelAt 11345 u ∅ := {
  shift:=w,pencil₀:=0,pencil₁:=0
  pencil₀_degree:=by rw[degree_zero];exact WithBot.bot_lt_coe _
  pencil₁_degree:=by rw[degree_zero];exact WithBot.bot_lt_coe _
  E:=E,factor:=R,Q:=Q,A₀:=A,A₁:=D,word:=r
  word_fixed:=h.prime
  word_deleted:=fun i hi=>(Finset.notMem_empty i hi).elim
  E_monic:=hn,E_nodes:=he,factor_nodes:=fun i _=>hr i
  coprime_factor:=hf.of_isCoprime_of_dvd_right hR
  offset_proper:=degree_mod_lt _ hn.ne_zero,offset_reduced:=hq
  adjacent_coprime:=(h.sep.of_isCoprime_of_dvd_left hd).of_isCoprime_of_dvd_right (_root_.map_dvd turn hd)
  amplitudes_primitive:=hcop
  first_amplitude_unit:=hf.symm.of_isCoprime_of_dvd_left ⟨R,hA.trans (mul_comm ..)⟩
  height_bound:=by omega
  first_word:=fun i _=>h₀ i,second_word:=fun i _=>h₁ i }
 refine⟨u,M,rfl,rfl,rfl,rfl,rfl,EuclideanDomain.mod_add_div _ _,?_,hfee⟩
 intro z
 change R*(A+C (z-w)*D)=F z
 calc
  _=F w+C (z-w)*(F 1-F 0):=by rw[hA,hD];ring
  _=F z:=by rw[h.affine z,h.affine w,map_sub];ring
end Koala73.Slices.Orbit.Paired7101
end
end
section
set_option maxHeartbeats 1100000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Paired7101
/- DualJoint71 -/
section
open Polynomial Koala73.Protocol FrobeniusLocator
open scoped Classical
variable{r:I→K}{g F:Decoders}{t:Finset K}{B V:Polynomial K}{a b c:ℕ}{w:K}
variable{u:Words}{M:P1.ModelAt 11345 u ∅}
theorem code_bound{P:Polynomial K}(hp:P.degree<P0.k):P.natDegree≤131071:=by
 by_cases he:P=0
 · rw[he,natDegree_zero];decide
 exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt he).mpr hp)
theorem reduced_bound(M:P1.ModelAt 11345 u ∅):M.Q.natDegree≤M.E.natDegree:=by
 by_cases he:M.Q=0
 · rw[he,natDegree_zero];exact Nat.zero_le _
 exact(natDegree_lt_natDegree he M.offset_proper).le
theorem nojoint(H:Realizes r B V F a w M)(hb:0<B.natDegree)
  {S:Finset I}(hs:178295≤S.card):
  ¬(ExtendsOn P1.node (u 0) P0.k S∧ExtendsOn P1.node (u 1) P0.k S):=by
 rintro ⟨⟨P,hp,hx⟩,⟨Q,hq,hy⟩⟩
 let W:=M.A₀*Q-M.A₁*(P+C M.shift*Q)
 have hd:M.E*W=M.A₀*M.Q:=by
  apply sub_eq_zero.mp
  by_contra hn
  have hsz:S.card≤(M.E*W-M.A₀*M.Q).natDegree:=by
   apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hn P1.node.injective.injOn
   intro i hi
   have h0:=M.first_word i (Finset.notMem_empty _)
   have h1:=M.second_word i (Finset.notMem_empty _)
   rw[H.plane₀,eval_zero,sub_zero] at h0
   rw[H.plane₁,eval_zero,sub_zero] at h1
   simp only[W,eval_sub,eval_add,eval_mul,eval_C,hx i hi,hy i hi]
   linear_combination M.A₀.eval (P1.node i)*h1-M.A₁.eval (P1.node i)*h0
  have hmax:=M.height_bound
  unfold P0.amplitudeDegree at hmax
  have hc:(P+C M.shift*Q).natDegree≤131071:=
   (natDegree_add_le ..).trans (max_le (code_bound hp) ((natDegree_C_mul_le ..).trans (code_bound hq)))
  have hW:W.natDegree≤142416:=by
   apply(natDegree_sub_le ..).trans
   exact max_le (natDegree_mul_le.trans (by have:=code_bound hq;omega))
    (natDegree_mul_le.trans (by omega))
  have hq':=reduced_bound M
  have hu:(M.E*W-M.A₀*M.Q).natDegree≤153761:=by
   apply(natDegree_sub_le ..).trans
   exact max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega))
  omega
 have he:=(M.first_amplitude_unit.mul_left M.offset_reduced).symm.isUnit_of_dvd
  (show M.E∣M.A₀*M.Q from ⟨W,hd.symm⟩)
 have hz:=natDegree_eq_zero_of_isUnit he
 rw[H.norm,natDegree_normalize] at hz
 omega
end
/- DualMark71 -/
section
open Polynomial Koala73.Protocol
open scoped Classical
variable{r:I→K}{g F:Decoders}{t:Finset K}{B V:Polynomial K}{a b c:ℕ}{w z:K}
variable{u:Words}{M:P1.ModelAt 11345 u ∅}
variable(h:Chord r g t B V F a w)(H:Realizes r B V F a w M)
include H in
theorem overhead:M.overhead=(B.natDegree:ℤ)-a:=by
 have:=H.fee
 rw[P1.ModelAt.overhead,H.norm,natDegree_normalize]
 omega
include h H
theorem quotient(hz:z∈t):
  ∃P:Polynomial K,M.E*P=C (M.label z)*M.Q+M.factor*M.amplitude z*g z ∧
   P.degree<P0.k:=by
 have hd:M.E∣C (M.label z)*M.Q+M.factor*M.amplitude z*g z:=by
  rw[H.amplitude,P1.ModelAt.label,H.start]
  have h₀:M.E∣C (z-w)*V+F z*g z:=by rw[H.norm];exact normalize_dvd_iff.mpr (h.residue z hz)
  have h₁:M.E∣C (z-w)*(M.E*(V/M.E)):=
   dvd_mul_of_dvd_right (dvd_mul_right ..) _
  convert dvd_sub h₀ h₁ using 1
  linear_combination C (z-w)*H.residue
 obtain⟨P,hP⟩:=hd
 refine⟨P,hP.symm,?_⟩
 by_cases hn:P=0
 · rw[hn,degree_zero];exact WithBot.bot_lt_coe _
 have he:M.E.natDegree=B.natDegree:=by rw[H.norm,natDegree_normalize]
 have hq:=(natDegree_C_mul_le (M.label z) M.Q).trans (reduced_bound M)
 have h₀:(M.factor*M.amplitude z*g z).natDegree≤131071+B.natDegree:=by
  rw[H.amplitude]
  apply natDegree_mul_le.trans
  rw[h.height z hz]
  have:=h.price
  have:=h.degree z hz
  omega
 have hm:=natDegree_add_le (C (M.label z)*M.Q) (M.factor*M.amplitude z*g z)
 rw[hP,natDegree_mul M.E_monic.ne_zero hn] at hm
 apply(natDegree_lt_iff_degree_lt hn).mp
 change P.natDegree<131072
 omega
theorem mark(hz:z∈t)(hm:178295≤(marks r (g z)).card):
  Nonempty (P1.MarkAt (A:=178295) M z (g z)):=by
 obtain⟨P,hP,hk⟩:=quotient h H hz
 have hh (i:I) (hi:i∈marks r (g z)):(g z).eval (P1.node i)=M.word i:=by
  rw[H.word]
  exact(Finset.mem_filter.mp hi).2
 have hh' (i:I) (hi:i∈marks r (g z)):P.eval (P1.node i)=u 0 i+z*u 1 i:=by
  apply mul_left_cancel₀ (M.E_nodes i)
  have he:=congrArg (fun T:Polynomial K=>T.eval (P1.node i)) hP
  simp only[P1.ModelAt.amplitude,P1.ModelAt.label,eval_mul,eval_add,eval_C,hh i hi] at he
  have h0:=M.first_word i (Finset.notMem_empty _)
  have h1:=M.second_word i (Finset.notMem_empty _)
  rw[H.plane₀,eval_zero,sub_zero] at h0
  rw[H.plane₁,eval_zero,sub_zero] at h1
  linear_combination he-h0-(z-M.shift)*h1
 let bad:P1.BadMarkAt 178295 u z:=⟨marks r (g z),P,hm,hk,hh',nojoint H h.width hm⟩
 refine⟨bad,by simp,h.fixed z hz,Or.inr ?_,hh,?_,?_⟩
 · rw[overhead H]
   change _≤(131072:ℤ)-1+_
   have:=h.degree _ hz
   have:=h.price
   omega
 · have he:=(h.clean z hz).symm.of_isCoprime_of_dvd_right
    (show M.E∣B from H.norm.symm ▸ normalize_dvd_iff.mpr (dvd_refl B))
   rw[←H.amplitude] at he
   exact he.of_mul_left_right
 · rw[P1.ModelAt.decoder,H.plane₀,H.plane₁,mul_zero,sub_zero,sub_zero]
   change M.E*P-_=_
   rw[hP,add_sub_cancel_left]
end
end Koala73.Slices.Orbit.Paired7101
end
end
end
noncomputable section
namespace Koala73.Slices.Orbit.Paired7101
open Koala73.Protocol
open scoped Classical
variable{r:I→K}{g F:Decoders}{t:Finset K}{B V:Polynomial K}{a:ℕ}{w:K}
theorem family(h:Chord r g t B V F a w)(hb:B.natDegree+a≤11345)
  (hm:∀z∈t,178295≤(marks r (g z)).card):
  ∃(u:Words) (M:P1.ModelAt 11345 u ∅) (U:P1.FamilyAt 178295 M t),
  Realizes r B V F a w M∧M.E.natDegree=B.natDegree ∧
  M.overhead=(B.natDegree:ℤ)-a∧U.scalar=g∧M.word=r:=by
 obtain⟨u,M,H⟩:=model h (by omega)
 let U:P1.FamilyAt 178295 M t:=
  ⟨g,fun z hz=>(mark h H hz (hm z hz)).some,h.inj⟩
 exact⟨u,M,U,H,by rw[H.norm,Polynomial.natDegree_normalize],overhead H,rfl,H.word⟩
end Koala73.Slices.Orbit.Paired7101
end
end
