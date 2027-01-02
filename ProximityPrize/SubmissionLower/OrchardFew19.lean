import ProximityPrize.SubmissionLower.OrchardSingle19
import ProximityPrize.SubmissionLower.MinorJoint19
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
section
noncomputable section
namespace aaa.bo9
open bn8 MvPolynomial Finset abk.Geometry abk.Protocol boo.boP
open scoped Classical Pointwise
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "primeK" => (2130706433:ℕ)
variable{E F:Type} [Field E][Infinite E][CharP E primeK][Field F]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.bom}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j:K→J→E}{G:Ideal (Poly E)}
  {B:Box J}{r:bon}{n s v l m h:ℕ}{U V R H A:Poly E}
  {φ:Poly E →+* F}{δ:Derivation ℤ F F}{M:aeH E J}
local notation "ν" => algebraMap (Polynomial k) E
open abk.agR bn6 adI.hI3 aae aeP adI.Mix.Profile
variable{T₀:Finset K}{P:Polynomial (Poly E)}{a u L q g z:ℕ}
open adI ProximityPrize.Benchmark abk.asb adI.nFt
variable{ρ:K →+* k}
local notation "toE" => MvPolynomial.map (σ:=J) (algebraMap (Polynomial k) E)
open aaq Raw
variable{wide:Bool}{base:bGa k f j}
  {I C₀ I₀ I₁:Finset (Poly E)}{S:Finset K}
  {F₀ H₀:ahI k}{W:Finset (ahI k)}
open aap
local notation "jets" => ajD E ρ f
variable{env:bGa k f (ajD E ρ f)}
  [CharP k primeK][IsAlgClosed k]
  {a₁ u₁ n₁ r₁ r₂:ℕ}{G₀:ahI k}
variable{M:Poly E→ℚ}{g₀:Poly E→K→ℕ}
namespace nFU
variable(p:nFU E ρ f F₀ env I wide)
include p
theorem nGt(hm:∀H∈I,aaa.bo9.minor H):
  ∃M g,Normal env I wide M g:=by
 have hn:=p.toShort.pos (by simp only[nGw];decide)
 have hex (H:Poly E) (x:K):∃n,H∈I→Exact (jets x) H n:=by
  by_cases hi:H∈I
  · obtain⟨n,he⟩:=Exact.aAQ (jets x) (p.atoms _ hi).1.ne_zero
    exact⟨n,fun _=>he⟩
  exact⟨0,fun hH=>(hi hH).elim⟩
 choose g he using hex
 have hv (x) (h:x∈region f.aaR jets I):eval (jets x) (∏H∈I,H)=0:=
  (mem_filter.mp h).2
 refine⟨_,g,asq (nFK he hv).1,he,rfl,?_⟩
 exact env.abd.nFN (Subset.refl _) nFL
  (p.group (Subset.refl _) hn (fun H hh=>(hm H hh).1))
  (fun H hh=>p.see hh (hm H hh).1) hv he
theorem nGv(hm:∀H∈I,aaa.bo9.minor H)
  (hb:∀H∈I,(gWq f.aaR jets H).card≤dNi*dLT H.totalDegree (idx H))
  (hd:Distributed f.aaR jets I M):
  dGw.Bounds I MvPolynomial.totalDegree idx M:=by
 refine⟨p.nGx hm,p.degree,p.order,p.defect,?_,?_⟩
 · intro A ha
   have hu:=(p.data ha (hm A ha).1).low
   refine⟨⟨hu,aCn A,(hm A ha).2,?_⟩,(hd.single ha).trans (Nat.cast_le.mpr (hb A ha))⟩
   have hc:gw5 A.totalDegree (idx A)≤nGu A.totalDegree (idx A):=by
    unfold gw5 nGu;omega
   refine le_trans ?_ (hd.floor p.toShort p.toBundle ha).le
   rw[Nat.cast_mul]
   exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) (Nat.cast_nonneg _)
 rw[Nat.cast_mul]
 exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (nF8 I)) (Nat.cast_nonneg _)) (p.mass hd)
end nFU
end aaa.bo9
end
end
section
noncomputable section
namespace aaa.bo9
open bn8 MvPolynomial Finset abk.Geometry abk.Protocol boo.boP
open scoped Classical Pointwise
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "primeK" => (2130706433:ℕ)
variable{E F:Type} [Field E][Infinite E][CharP E primeK][Field F]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.bom}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j:K→J→E}{G:Ideal (Poly E)}
  {B:Box J}{r:bon}{n s v l m h:ℕ}{U V R H A:Poly E}
  {φ:Poly E →+* F}{δ:Derivation ℤ F F}{M:aeH E J}
local notation "ν" => algebraMap (Polynomial k) E
open abk.agR bn6 adI.hI3 aae aeP adI.Mix.Profile
variable{T₀:Finset K}{P:Polynomial (Poly E)}{a u L q g z:ℕ}
open adI ProximityPrize.Benchmark abk.asb adI.nFt
variable{ρ:K →+* k}
local notation "toE" => MvPolynomial.map (σ:=J) (algebraMap (Polynomial k) E)
open aaq Raw
variable{wide:Bool}{base:bGa k f j}
  {I C₀ I₀ I₁:Finset (Poly E)}{S:Finset K}
  {F₀ H₀:ahI k}{W:Finset (ahI k)}
open aap
local notation "jets" => ajD E ρ f
variable{env:bGa k f (ajD E ρ f)}
  [CharP k primeK][IsAlgClosed k]
  {a₁ u₁ n₁ r₁ r₂:ℕ}{G₀:ahI k}
variable{M:Poly E→ℚ}{g₀:Poly E→K→ℕ}
def dGI:Prop:=
 ∀{k E:Type} [Field k] [Field E] [Infinite k] [Infinite E] [IsAlgClosed k]
  [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  [CharP k primeK][CharP E primeK]{ρ:K →+* k}{f:Family}{F₀:ahI k}
  {base:bGa k f (ajD E ρ f)}{I:Finset (Poly E)}{wide:Bool}
  {M:Poly E→ℚ},nFU E ρ f F₀ base I wide→(∀H∈I,minor H) →
   Distributed f.aaR (ajD E ρ f) I M→2≤I.card →
   dGw.rem (nFu I) (kYI I)→False
theorem dGK(hc:dGI):dGH:=by
 apply nHc nHa
 intro k E _ _ _ _ _ _ _ _ _ ρ f P env I wide p hm hb
 obtain⟨M,g,h⟩:=p.nGt hm
 have he:=p.nGv hm hb h.toDistributed
 rcases he.gjz wide (nFS k f.aaR (ajD E ρ f)) with a|a
 · exact hc p hm h.toDistributed (p.nGx hm) a
 apply h.direct
 obtain⟨hb,hu⟩:=p.equation (Subset.refl I)
 unfold nFH
 dsimp only
 rw[hb,hu]
 exact a
theorem nG5{B U D:ℕ}(hb:B≤48)(hu:U≤20)(hd:D≤U):
  target B U D=84208+114*B+979*U+(if 35≤B then 700 else 0):=by
 simp only[target]
 split_ifs<;>omega
theorem nHb{B U D:ℕ}(hb:B≤48)(hu:U≤20)(hd:D≤U):
  nGB B U D=84164+114*B+979*U+(if 36≤B then 630 else 0):=by
 simp only[nGB]
 split_ifs<;>omega
theorem dGF{B U:ℕ}(he:dGw.rem B U):B≤48∧11≤U∧U≤20:=by
 unfold dGw.rem at he
 omega
theorem nG6(p:nFU E ρ f F₀ env I wide)(d:Distributed f.aaR jets I M)
  (he:dGw.rem (nFu I) (kYI I)):
  (dNi:ℚ)*(84164+114*(nFu I:ℚ)+979*(kYI I:ℚ)+(if 36≤nFu I then 630 else 0))≤ ∑H∈I,M H:=by
 have h:=p.mass d
 obtain⟨hb,_,hu⟩:=dGF he
 have hd:ati I≤kYI I:=sum_le_sum fun H _=>Nat.sub_le _ _
 have hle:84164+114*nFu I+979*kYI I+(if 36≤nFu I then 630 else 0)≤asW I:=by
  exact(nHb hb hu hd).ge.trans (nF8 I)
 have hc:=mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℚ) |>.mpr hle) (Nat.cast_nonneg (α:=ℚ) dNi)
 exact_mod_cast hc.trans h
theorem nG7(p:nFU E ρ f F₀ env I wide)(d:Distributed f.aaR jets I M)
  (he:dGw.rem (nFu I) (kYI I))(hh:H∈I):
  (dNi:ℚ)*(114*H.totalDegree+979*(idx H:ℚ))<M H:=by
 have h:=d.share p.toShort (singleton_subset_iff.mpr hh) (singleton_nonempty H)
 have⟨hb,hu,hd⟩:=unpair (singleton_subset_iff.mpr hh)
 simp only[sdiff_singleton_eq_erase,nFu,kYI,ati,sum_singleton] at hb hu hd
 obtain⟨hx,_,hy⟩:=dGF he
 have ht (C:Finset (Poly E)):ati C≤kYI C:=sum_le_sum fun H _=>Nat.sub_le _ _
 have hv:114*H.totalDegree+979*idx H+asW (I.erase H)≤asW I:=by
  change nFu I=nFu (I.erase H)+H.totalDegree at hb
  change kYI I=kYI (I.erase H)+idx H at hu
  by_cases hm:nFy I
  · refine le_trans (Nat.add_le_add_left (nG9 (I.erase H)) _) ?_
    rw[asW,if_pos hm,nG5 hx hy (ht I),nG5 (by omega:nFu (I.erase H)≤48)
     (by omega:kYI (I.erase H)≤20) (ht _)]
    split_ifs<;>omega
  have hm':¬nFy (I.erase H):=fun hf=>hm (nG8 (erase_subset _ _) hf)
  rw[asW,asW,if_neg hm,if_neg hm',nHb hx hy (ht I),nHb (by omega:nFu (I.erase H)≤48)
   (by omega:kYI (I.erase H)≤20) (ht _)]
  split_ifs<;>omega
 simp only[sum_singleton,sdiff_singleton_eq_erase] at h
 have hw:=mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℚ) |>.mpr hv) (Nat.cast_nonneg (α:=ℚ) dNi)
 push_cast at hw
 rw[mul_add] at hw
 exact lt_of_add_lt_add_right (hw.trans_lt h)
end aaa.bo9
end
end
