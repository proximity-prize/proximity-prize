import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic
import ProximityPrize.SubmissionLower.LinearSmallFast19
import ProximityPrize.SubmissionLower.SproutForm19
import ProximityPrize.SubmissionLower.OrchardTwin19
import ProximityPrize.SubmissionLower.ClusterStart19
import ProximityPrize.SubmissionLower.EntryPocket
import ProximityPrize.SubmissionLower.FixedPriorUnion19
import ProximityPrize.SubmissionLower.LinearSmallSurplus19
import ProximityPrize.SubmissionLower.BlossomExtract19
import ProximityPrize.SubmissionLower.LinearFlexLaunch19
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Spring
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{α β:k}{n i j t r m d w:ℕ}
local notation "Form₄" => Form k
local notation "T" => Polynomial (Form k)
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Fin 4)
open Raw Mix
set_option maxHeartbeats 220000
theorem bundled(A:Quota)(V:Fin (A.N+1)→Form k)
  (hV:∀i,V i∈Quota.tranche k A i.val):
  Qualified (bundle V) A.D A.W∧Below 132178 (ceiling A) 0 (bundle V):=by
 have he (i:ℕ) (hi:(bundle V).coeff i≠0):
   i≤A.D∧4*i≤A.W∧(bundle V).coeff i∈box k (A.D-i) (A.W-4*i) (A.W-4*i) ∧
   altitude 132178 ((bundle V).coeff i)<ceiling A-i*132178:=by
  have hil:i<A.N+1:=by
   by_contra! hh
   exact hi (bundle_stop V hh)
  rw[bundle_coeff V hil] at hi ⊢
  have h₁:=left_ne_zero_of_mul hi
  have h₂:=right_ne_zero_of_mul hi
  obtain⟨x,hx⟩:=MvPolynomial.support_nonempty.mpr h₁
  have hv:V ⟨i,hil⟩∈Quota.tranche k A i:=hV ⟨i,hil⟩
  have hh:=series_mem.mp hv x hx
  have ht:=Quota.tile.mp hh.1
  have hm:0<A.ceiling i:=by have:=hh.2;clear * - hil hh; omega
  have hx':=(physical_iff hm).mp (Quota.collect_physical hv)
  rw[altitude_mul h₁ h₂,weight_height,add_zero]
  refine⟨?_,?_,?_,hx'.2⟩
  · unfold Quota.Ok at ht;clear * - hil ht; omega
  · unfold Quota.Ok at ht;clear * - hil ht; omega
  have hq:V ⟨i,hil⟩∈box k (A.D-i) (A.W-4*i) (A.W-4*i):=by
   apply mem_box.mpr
   intro x hx
   obtain⟨ha,hb,_⟩:=entry.mp (mem_box.mp hx'.1 x hx)
   exact entry.mpr ⟨ha,hb,by rw[ord_eq] at hb;clear * - hil hb; omega⟩
  rw[mul_comm (V ⟨i,hil⟩) _,weightUnit,←map_pow (cc)]
  exact coeff_box (C ((-24:k)⁻¹)^i) hq
 refine⟨fun i hi=>⟨(he i hi).1,(he i hi).2.1,(he i hi).2.2.1⟩,?_⟩
 intro i hi
 have:=(he i hi).2.2.2
 clear * - this; omega
variable[CharP k 2130706433]
theorem unit_mul:weightUnit k*(-24)=(1:Form₄):=by
 have hn:(-24:k)≠0:=neg_ne_zero.mpr (by
  simpa only[Nat.cast_ofNat] using (CharP.cast_eq_zero_iff k 2130706433 24).not.mpr (by decide))
 let φ:k →+* Form k:=(cc).comp C
 have he:φ ((-24:k)⁻¹)*φ (-24)=1:=by rw[←map_mul,inv_mul_cancel₀ hn,map_one]
 rw[map_neg,map_ofNat] at he
 exact he
theorem bundle_live{N:ℕ}{V:Fin N→Form k}(h:∃i,V i≠0):bundle V≠0:=by
 obtain⟨i,hi⟩:=h
 have hu:weightUnit k≠0:=left_ne_zero_of_mul (show weightUnit k*(-24)≠0 by rw[unit_mul];exact one_ne_zero)
 intro he
 have hx:=bundle_coeff V i.isLt
 rw[he,coeff_zero] at hx
 exact(mul_ne_zero hi (pow_ne_zero i.val hu)) hx.symm
theorem plug_unit(α β:k):
  plug α β (C (weightUnit k))*plug α β Polynomial.X=top α:=by
 rw[plug_X,plug_C,weightUnit,tube_C,←mul_assoc]
 have he:=congrArg C (unit_mul (k:=k))
 rw[map_mul,map_neg,map_ofNat,map_one] at he
 rw[weightUnit] at he
 rw[he,one_mul]
theorem bundle_plug{N:ℕ}(V:Fin N→Form k)(y:Form k):
  eval y (plug α β (bundle V)) =
   ∑i:Fin N,(xx 3+lineX α*y)^i.val*tube α β (V i):=by
 rw[bundle,ofFn_eq_sum_monomial,map_sum,eval_finsetSum]
 apply sum_congr rfl
 intro i _
 rw[←C_mul_X_pow_eq_monomial,map_mul C,map_pow C,map_mul,map_mul,map_pow,map_pow,
  mul_assoc,←mul_pow,plug_unit,plug_C,eval_mul,eval_C,eval_pow,top,eval_add,eval_C,
  eval_mul,eval_C,eval_X,mul_comm]
end Aster71.Contact.Spring
end
end
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Spring
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{α β:k}{n i j t r m d w:ℕ}
local notation "Form₄" => Form k
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Fin 4)
open Mix ProximityPrize.Benchmark Koala73.Protocol Koala73.Geometry Koala73.Loom Koala73.Pivot7101
variable[CharP k 2130706433][Infinite k]
structure Collected(ρ:K →+* k) (fam:Family) (n w r H:ℕ)
  (Q:Polynomial (Form k)):Prop where
 live:Q≠0
 fit:Qualified Q n w
 level:Below 132178 H 0 Q
 hits:∀u:List (Fin 5),u.length<r→ ∀z∈fam.labels,
  readAt ((fam.g z).map ρ) (mixed u Q)=0
theorem acquire(ρ:K →+* k)(fam:Family)(fit:Fits fam 132178)
  (A:Quota)(hm:A.depth≤A.M)
  (hs:262144*(∑i∈range (A.N+1),A.bill i) < ∑i∈range (A.N+1),A.size i):
  ∃Q,Collected ρ fam A.D A.W A.depth (ceiling A) Q:=by
 obtain⟨V,hV,hne,hc⟩:=Quota.interpolate (T:=A) (grid ρ) (word ρ fam)
  IRSProfile.card_index hs
 obtain⟨hq,hh⟩:=bundled A V hV
 have ht (i):Flat (grid ρ i) (word ρ fam i) A.M (bundle V):=by
  refine flat_iff.mpr (fun y=> ?_)
  rw[bundle_plug]
  exact hc i y
 have hb:ceiling A+(A.depth-1)*46108≤A.M*178286:=by unfold ceiling;clear * - hm; omega
 refine⟨bundle V,bundle_live hne,hq,hh,?_⟩
 intro u hu z hz
 exact family_vanishes ρ fam fit ht hh hm hb u hu hz
end Aster71.Contact.Spring
end
end
section
end
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Spring
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{α β:k}{n i j t r m d w:ℕ}
local notation "Form₄" => Form k
local notation "T" => Polynomial (Form k)
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Fin 4)
open Mix ProximityPrize.Benchmark Koala73.Protocol Koala73.Geometry Koala73.Loom Koala73.Pivot7101
variable[CharP k 2130706433][Infinite k]
end Aster71.Contact.Spring
end
end
section
set_option maxRecDepth 18000
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Orchard
open Integral19 MvPolynomial Finset Koala73.Geometry Koala73.Protocol Pole.Cluster
open scoped Classical Pointwise
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "primeK" => (2130706433:ℕ)
variable{E F:Type} [Field E][Infinite E][CharP E primeK][Field F]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.MidBasis}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j:K→J→E}{G:Ideal (Poly E)}
  {B:Box J}{r:MidRate}{n s v l m h:ℕ}{U V R H A:Poly E}
  {φ:Poly E →+* F}{δ:Derivation ℤ F F}{M:Motion E J}
local notation "ν" => algebraMap (Polynomial k) E
open Koala73.Loom Blossom Contact.LinearFlex19 Census Layers Contact.Mix.Profile
variable{T₀:Finset K}{P:Polynomial (Poly E)}{a u L q g z:ℕ}
inductive Plan(q:ℕ):ℕ→ℕ→ℕ→ℕ→ℕ→ Prop
 | cubic (h:q≤3):Plan q 366 185 2370000000 2364933434 6000
 | higher (h:4≤q):Plan q 272 117 5821000000 5820000000 16000
theorem Plan.prices(h:Plan q s v z g m):
  272≤ s∧117≤v∧5000≤ m ∧
  354069/(120:ℚ)*(m/120)+354069/120*(2/120)≤(z:ℚ)/120^2 ∧
  (g:ℚ)/120^2+354069/120*(2/120)≤(z:ℚ)/120^2:=by
 cases h<;>norm_num
theorem Context.charge(c:Context b κ₀ ι d j T n r)(hn:2*r.beta≤n)
  (data:Data k d j T₀ P)(sub:T⊆T₀)
  (pl:Plan P.natDegree s v z g m)(he:Speeds B 120 s v)
  (hH:Prime H)(hLaw:Law H 3 335 145)(hi:3∈H.vars)
  (hBox:PolyBox k L H)(hL:L≤1100000000)
  (aux:pocketWitness k T₀ j 540 H)
  (hp:G.IsPrime)(hd:dim G=2)(hz:∀x∈T,j x∈zeroLocus E G)
  (hm:H∈G)
  (cur:RateCap (B.chart E) G T j (fun _=>1) 1 (354069/(120:ℚ))):
  Bound B G T j 120 z:=by
 obtain⟨V,hV,hVd,hVw,hVk,hVz⟩:=aux
 obtain⟨hs,hv,hk,hw,hg⟩:=pl.prices
 by_contra hex
 obtain⟨F,inst,φ,δ,R,a,hφ,site,hr,ha,hR,hsep,hRk,haux,S,hST,hh,hreg,hns,hx⟩:=
  c.jets.bud19 he (by omega) (by omega) hp hd hz hm hH hLaw hi le_rfl le_rfl hBox hL
   hV hVd hVw hVk (fun x h=>hVz _ (sub h)) c.natDeriv cur (by positivity) hk hw hg hex
 have ready:Ready k d j S G R φ δ:=
  ⟨hφ.symm,site,⟨hr.ordinary,hr.index.mono (by omega),hr.upper⟩,hR,hsep,hRk,haux,hreg⟩
 apply hx
 cases pl with
 | cubic hq=>exact(c.sub hST).lowChart hn ready data (hST.trans sub) he hq hh
 | higher hq=>exact(c.sub hST).highChart hn ready data (hST.trans sub) he hq hh
theorem Context.curves(c:Context b κ₀ ι d j T n r)(hn:2*r.beta≤n)
  (he:Speeds B 120 s v)(hs:272≤ s)(hv:117≤v)
  (hLaw:Law H 3 335 145)(hi:3∈H.vars):
  RateCap (B.chart E) (Ideal.span {H}) T j (fun _=>1) 1 (354069/(120:ℚ)):=by
 have hs':Speeds B 40 816 351:=
  ⟨he.first,he.second,by decide,by decide,by decide,
   le_trans (show 40*816≤120*s by omega) he.horizontal,
   le_trans (show 40*351≤120*v by omega) he.vertical⟩
 have⟨_,_,_,hl,hu,_⟩:=c.valid.bounds
 refine(c.jets.mid_curve hLaw hi (by decide:335<primeK) hs'
  (by decide) (by decide) c.valid hn (by omega)).mono ?_
 have ha:(r.c:ℚ)+1≤118023:=by exact_mod_cast hu
 linarith only[ha]
theorem Context.scene(c:Context b κ₀ ι d j T₀ n r)(hn:2*r.beta≤n)
  (data:Data k d j T₀ P)(sub:T⊆T₀)
  (pl:Plan P.natDegree s v z g m)(he:Speeds B 120 s v)(std:B.Standard)
  (hH:TypeCap H a u)(ha:a≤335)(hu:u≤145)(hd:pderiv 3 H≠0)
  (hBox:PolyBox k L H)(hL:L≤1100000000)(aux:pocketWitness k T₀ j 540 H)
  {w:K→ℕ}(orders:∀x∈T,H∈thick (j x) (w x))
  (weight:0 < ∑x∈T,w x):
  B.Scene H T j w ((z:ℚ)/120^2) (354069/(120:ℚ)):=by
 have hi:3∈H.vars:=by by_contra hh;exact hd (pderiv_eq_zero_of_notMem_vars hh)
 have hLaw:Law H 3 335 145:=
  ⟨hH.degree.le.trans ha,(highest Fin.val H).mono (hH.index.le.trans hu),by intro i _;omega⟩
 have hc:=(c.sub sub).curves hn he pl.prices.1 pl.prices.2.1 hLaw hi
 refine⟨hH.prime,std,orders,weight,?_,hc,by positivity,by positivity⟩
 intro I hI hp hdim
 rw[←load_incident]
 have hsub:incident I T j⊆T:=incident_sub
 exact(c.sub (hsub.trans sub)).charge hn data (hsub.trans sub) pl he hH.prime hLaw hi
  hBox hL aux hp hdim (fun _ h=>(mem_incident.mp h).2)
  (hI (Ideal.mem_span_singleton_self H)) ((hc.restrict hI).sub hsub)
end Aster71.Orchard
end
end
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Spring
open Finset Polynomial
open scoped Classical
variable{k:Type} [Field k]{α β:k}{n i j t r m d w:ℕ}
local notation "Form₄" => Form k
local notation "cc" => MvPolynomial.C (σ:=Fin 4) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Fin 4)
open Mix ProximityPrize.Benchmark Koala73.Protocol Koala73.Geometry Koala73.Loom Koala73.Pivot7101
variable[CharP k 2130706433][Infinite k]
theorem acquire3(ρ:K →+* k)(fam:Family)(fit:Fits fam 132178):
  ∃Q,Collected ρ fam 184 94 3 (137*178286-2*46108) Q:=
 acquire ρ fam fit Quota.naE6 (by decide) Quota.surplus3
theorem acquire2(ρ:K →+* k)(fam:Family)(fit:Fits fam 132178):
  ∃Q,Collected ρ fam 141 74 2 (105*178286-46108) Q:=
 acquire ρ fam fit Quota.na0d (by decide) Quota.surplus2
theorem acquire1(ρ:K →+* k)(fam:Family)(fit:Fits fam 132178):
  ∃Q,Collected ρ fam 97 50 1 (72*178286) Q:=
 acquire ρ fam fit Quota.na11 (by decide) Quota.surplus1
open Integral19
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {ρ:K →+* k}{fam:Family}{H:ℕ}{Q:Polynomial (Form k)}
local notation "toE" => MvPolynomial.map (σ:=Fin 4) (algebraMap (Polynomial k) E)
theorem Collected.origin{D:Derivation ℤ E E}(h:Collected ρ fam n w r H Q)
  (hd:NaturalDeriv k D):
  Origin D fam.labels (fun z=>point E ((fam.g z).map ρ)) (Q.map toE) n w r:=
 Origin.lift hd _ h.live h.fit (fun a ha z hz=>h.hits a ha z hz)
theorem Collected.altitude(h:Collected ρ fam n w r H Q)
  (i:ℕ)(hi:Q.coeff i≠0):
  Raw.altitude 0 (Q.coeff i)≤H:=by
 have he:=h.level i hi
 exact(Raw.altitude_mono (Nat.zero_le 132178) _).trans (by clear * - he; omega)
end Aster71.Contact.Spring
end
end
section
set_option maxRecDepth 18000
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Orchard
open Integral19 MvPolynomial Finset Koala73.Geometry Koala73.Protocol Pole.Cluster
open scoped Classical Pointwise
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "primeK" => (2130706433:ℕ)
variable{E F:Type} [Field E][Infinite E][CharP E primeK][Field F]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.MidBasis}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j:K→J→E}{G:Ideal (Poly E)}
  {B:Box J}{r:MidRate}{n s v l m h:ℕ}{U V R H A:Poly E}
  {φ:Poly E →+* F}{δ:Derivation ℤ F F}{M:Motion E J}
local notation "ν" => algebraMap (Polynomial k) E
open Koala73.Loom Blossom Contact.LinearFlex19 Census Layers Contact.Mix.Profile
variable{T₀:Finset K}{P:Polynomial (Poly E)}{a u L q g z:ℕ}
open Contact ProximityPrize.Benchmark Koala73.Pivot7101 Contact.Spring
variable{ρ:K →+* k}
local notation "toE" => MvPolynomial.map (σ:=J) (algebraMap (Polynomial k) E)
theorem context(base:MidConcrete k f j):
  ∃ρ:K →+* k,Context base.basis ρ base.ι base.d j f.labels primeK base.rate ∧
   2*base.rate.beta≤primeK:=by
 obtain⟨ρ,hρ⟩:=base.properties.inclusion
 have h:=base.rates.bounds
 refine⟨ρ,⟨base.jets_at (Subset.refl _),hρ,base.properties.deriv,base.properties.char,
  base.rates,by omega,le_rfl,base.rates.ceiling⟩,by omega⟩
variable[CharP k primeK][Infinite k]
theorem from_collection(hd:NaturalDeriv k d)
  (h:∃R,Collected ρ f n v m L R):
  ∃R:Polynomial (Form k),R≠0∧ordinary R≤n∧index R≤v∧vertical R≤L ∧
   Origin d f.labels (fieldJet E ρ f) (R.map toE) n v m:=by
 obtain⟨R,h⟩:=h
 refine⟨R,h.live,ordinary_iff.mpr ?_,index_iff.mpr ?_,
  vertical_iff.mpr h.altitude,h.origin hd⟩
 · intro i hi
   obtain⟨ha,_,hb⟩:=h.fit i hi
   obtain⟨ht,_⟩:=full_box.mp hb
   omega
 intro i hi
 obtain⟨_,ha,hb⟩:=h.fit i hi
 obtain⟨_,ht⟩:=full_box.mp hb
 clear * - ha ht; omega
theorem supply(ρ:K →+* k)(fit:Contact.Fits f 132178)
  (hd:NaturalDeriv k d):∃P,Data k d (fieldJet E ρ f) f.labels P:=by
 obtain⟨P,hP⟩:=Triple.nr68 (from_collection hd (acquire3 ρ f fit))
 exact⟨P,from_collection hd (acquire1 ρ f fit),from_collection hd (acquire2 ρ f fit),
  hP,exists_linear ρ f fit E⟩
end Aster71.Orchard
end
end
