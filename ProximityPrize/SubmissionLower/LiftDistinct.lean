import ProximityPrize.SubmissionLower.DiagPhysical
import ProximityPrize.SubmissionLower.Sky021
import ProximityPrize.SubmissionLower.CropPole
import ProximityPrize.SubmissionLower.LiftPrereq
import ProximityPrize.SubmissionLower.LiftOrder
import ProximityPrize.SubmissionLower.LegacyPart183
import ProximityPrize.SubmissionLower.PluckerMobius
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.RingDivision
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
namespace Atlas71.Crop
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option maxSynthPendingDepth 16
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
noncomputable section
open K1 (I)
open K1_14 (L)
open K1_14_1 (PoleData CRTLift)
open Atlas71.Physical (denominator layer allowed horizon budget)

def gain(h:ℕ):ℤ:=
 6758129780906306221077120000000-2970463929157435677120000000*h

def mass(h:ℕ):ℤ:=Atlas71.Physical.mass h+gain h

theorem gain_eq(h:ℕ)(hi:h≤5433):
  (((3611999:ℕ):ℤ)+1)*(((277199:ℕ):ℤ)+1) *
   rebate 64489 88021 28892 4700 (131071+h-2*h) (64489*178363) 0=36*gain h:=by
 have hc:Fintype.card I=262144:=Fintype.card_fin _
 unfold gain rebate locBase ambBase
 rw[hc]
 push_cast [Nat.cast_sub (show 2*h≤131071+h by omega)]
 ring

theorem layer_rank{h:ℕ}(lo:980≤h)(hi:h≤5433)
  {Dpole:PoleData h}(Crt:CRTLift Dpole)(word:I→ L):
  mass h≤(Module.finrank L (layer (allowed Crt word) h 0):ℤ):=by
 have hlo:0<h:=by omega
 have hhi:h<K1.p:=by change h<2130706433;omega
 have hbound:=Diag.physical_rank_up hlo hhi Dpole Crt word
  64489 178363 (131071+h) 88021 28892 0 0 3611999 277199 4700
  (by decide) (by decide) (by decide) (by omega) (by omega)
 have hgain:=gain_eq h hi
 rw[hgain] at hbound
 unfold mass layer allowed horizon
 rw[Nat.sub_zero]
 linarith only[hbound,budget h]

theorem level880{h N:ℕ}(lo:980≤h)(hn:mass h≤N):
  (12238600:ℕ)*denominator*(3*h*88024)≤100000000*6*N:=by
 unfold mass Atlas71.Physical.mass gain at hn
 unfold denominator
 omega

theorem level1080{h N:ℕ}(lo:1515≤h)(hn:mass h≤N):
  (14194000:ℕ)*denominator*(3*h*88024)≤100000000*6*N:=by
 unfold mass Atlas71.Physical.mass gain at hn
 unfold denominator
 omega

end
end Atlas71.Crop
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasTop71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Physical
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
 polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
 residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
 hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2
 physical2 evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2
 seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
 triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable{R:Type} [CommRing R]{ι:Type}
open K1_13 (Geom Row jet OrderAt atJet shiftJet)
open Koala7000.IsolatedJet22J (BaseField Poly4)
open Koala7000.FloorBeforeFrob (sourceToPoly5 sourceToPoly5_hasseZ sourceToPoly5_hasseV
 seedToPoly5 polySeedToPoly5 hasseZ5)
variable{P:Source2}{z:K}{h a b d m n e:ℕ}{σ:Polynomial K}
variable{D w S A B τ v W k r i j l t:ℕ}
open Koala7000.StaticSurface (embedL4 zvCoeff4)
open Koala7000.StaticDiff (zCoeff)
open Koala7000.FloorBeforeFrob (Poly5 coeff_zCoeff zCoeff_coeff_sourceToPoly5 coeff_zvCoeff4 embedL4_injective)
abbrev Index:=Fin 3 →₀ ℕ
abbrev Tag:=Fin 2 →₀ ℕ
abbrev Slice:=MvPolynomial (Fin 4) L
abbrev Amb(D w A B k W:ℕ):=TriWeightedAmbient D w w (w/2) A B k W
def slice(P:Source2)(i j:ℕ):=zCoeff i ((sourceToPoly5 P).coeff j)
def part(x:Index)(a:ℕ):Fin 4 →₀ ℕ:=
 Finsupp.single 0 (x 0)+Finsupp.single 1 (x 1)+Finsupp.single 2 (x 2) +
  Finsupp.single 3 a
lemma read(P:Source2)(x:Index)(a:ℕ)(u:Tag):
  (zvCoeff4 P (u 0) (u 1)).coeff (part x a)=coeffAt2 P x a u:=by
 rw[coeff_zvCoeff4]
 have he_eq:jetMon3 (part x a 0) (part x a 1) (part x a 2)=x:=by
  ext k;fin_cases k<;>simp[part,jetMon3]
 have hm3:part x a 3=a:=by simp[part]
 have hu_eq:Finsupp.single (0:Fin 2) (u 0)+Finsupp.single 1 (u 1)=u:=by
  ext k;fin_cases k<;>simp
 rw[he_eq,hm3,hu_eq]
lemma down_amb(h:W≤v):Amb D w A B k W≤Amb D w A B k v:=by
 intro P hP x a u hn
 exact hP x a u (fun hx=>hn ⟨hx.1,hx.2.1,hx.2.2.trans_le (Nat.add_le_add_right h _)⟩)
lemma empty_amb(hk:2≤k)(h:P∈Amb D w A B k 0):P=0:=by
 ext x a u
 apply h
 intro hc
 have hu:=Nat.mul_le_mul_left (grade2 x) hk
 have hv:=hc.2.2
 unfold grade2 jetOrder2 at *
 omega
lemma tag_right{x:Index}{u:Tag}(h:P∈Amb D w A B k (W+1))
  (ha:coeffAt2 P x a u≠0)(hb:¬triWeightedEligible D w w (w/2) A B k W x a u):
  u 0≤A∧u 1≤B∧a+grade2 x*k=W+jetOrder2 x:=by
 have hh:triWeightedEligible D w w (w/2) A B k (W+1) x a u:=by
  by_contra hn
  exact ha (h _ _ _ hn)
 have hn:¬ a+grade2 x*k<W+jetOrder2 x:=fun he=>hb ⟨hh.1,hh.2.1,he⟩
 have hd:=hh.2.2
 exact⟨hh.2.1.1,hh.2.1.2,by omega⟩
def multi(b:Polynomial L)(r:ℕ):Slice:=
 ∑l∈range (r+1),MvPolynomial.monomial (Finsupp.single 3 l) (b.coeff l)
lemma multi_eq(b:Polynomial L)(hr:b.natDegree≤r):
  embedL4 (multi b r)=MvPolynomial.C (algebraMap (Polynomial L) BaseField b):=by
 have hh:=Polynomial.as_sum_range_C_mul_X_pow' b (Nat.lt_succ_of_le hr)
 unfold multi
 rw[map_sum]
 conv=>rhs;rw[hh,map_sum,map_sum]
 refine sum_congr rfl fun l _=> ?_
 rw[Koala7000.FloorBeforeFrob.embedL4_monomial,Polynomial.C_mul_X_pow_eq_monomial]
 simp[MvPolynomial.monomial_zero']
lemma part_add(x:Index)(a:ℕ)(hl:l≤r):
  part x (a+r)=part x (a+(r-l))+Finsupp.single 3 l:=by
 unfold part
 conv=>rhs;rw[add_assoc, ←Finsupp.single_add,show a+(r-l)+l=a+r by omega]
lemma high_eq(x:Index)(a:ℕ)(u:Tag)(b:Polynomial L)(r:ℕ)
  (hn:∀t:ℕ,a<t→coeffAt2 P x t u=0):
  (zvCoeff4 P (u 0) (u 1)*multi b r).coeff (part x (a+r)) =
   b.coeff r*coeffAt2 P x a u:=by
 rw[multi,mul_sum,MvPolynomial.coeff_sum]
 rw[sum_eq_single_of_mem r (by simp)]
 · rw[part_add x a (le_refl r),MvPolynomial.coeff_mul_monomial,read,
     Nat.sub_self,Nat.add_zero,mul_comm]
 · intro l hl hd
   replace hl:=Nat.le_of_lt_succ (mem_range.mp hl)
   rw[part_add x a hl,MvPolynomial.coeff_mul_monomial,read,hn _ (by omega),zero_mul]
lemma read_sum(T:Finset ι)(c:ι→ L)(f:ι→ Source2)(x:Index)(a:ℕ)(u:Tag):
  coeffAt2 (∑i∈T,c i•f i) x a u= ∑i∈T,c i*coeffAt2 (f i) x a u:=by
 induction T using Finset.induction_on with
 | empty=>simp[Koala6971.Order2.coeffAt2_zero]
 | insert i s h ih=>
  rw[sum_insert h,sum_insert h,Koala6971.Order2.coeffAt2_add,
   Koala6971.Order2.coeffAt2_smul,ih]
variable[Fintype ι]{f:ι→ Source2}
lemma relation(hf:∀i,f i∈Amb D w A B k (W+1))(b:ι→ Polynomial L)
  (hb:∀i,(b i).natDegree≤r)
  (hz:∀j l:ℕ, ∑i,algebraMap (Polynomial L) BaseField (b i)•slice (f i) j l=0):
  (∑i,(b i).coeff r•f i)∈Amb D w A B k W:=by
 intro x a u hn
 rw[read_sum]
 by_cases hc:∀i,coeffAt2 (f i) x a u=0
 · simp[hc]
 push Not at hc
 obtain⟨i,hi⟩:=hc
 obtain⟨_ha,_hj,he⟩:=tag_right (hf i) hi hn
 have hu:∀i t,a<t→coeffAt2 (f i) x t u=0:=by
  intro i t h
  apply hf i
  intro hq
  have hv:=hq.2.2
  omega
 have hz': ∑i,zvCoeff4 (f i) (u 0) (u 1)*multi (b i) r=0:=by
  apply embedL4_injective
  rw[map_sum,map_zero embedL4, ←hz (u 0) (u 1)]
  refine sum_congr rfl fun i _=> ?_
  rw[map_mul,multi_eq _ (hb i),slice,zCoeff_coeff_sourceToPoly5,
    MvPolynomial.smul_eq_C_mul,mul_comm]
 have hn':=congrArg (fun q:Slice=>q.coeff (part x (a+r))) hz'
 rw[MvPolynomial.coeff_sum,AddMonoidAlgebra.coeff_zero] at hn'
 refine Eq.trans ?_ hn'
 exact sum_congr rfl fun i _=>(high_eq x a u (b i) r (hu i)).symm
lemma free_layer(hf:∀i,f i∈Amb D w A B k (W+1))
  (ht:∀c:ι→ L,(∑i,c i•f i)∈Amb D w A B k W→ ∀i,c i=0):
  LinearIndependent BaseField (fun i (j l:ℕ)=>slice (f i) j l):=by
 rw[Fintype.linearIndependent_iff]
 intro c hc k
 by_contra hk
 obtain⟨d,hd⟩:=IsLocalization.exist_integer_multiples_of_finite
  (nonZeroDivisors (Polynomial L)) c
 simp only[IsLocalization.IsInteger,RingHom.mem_rangeS,Algebra.smul_def] at hd
 choose b hb using hd
 have hd0:=(map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) BaseField)).mpr
  (mem_nonZeroDivisors_iff_ne_zero.mp d.property)
 have hbk:b k≠0:=by
  intro h
  have h':=hb k
  rw[h,map_zero] at h'
  exact mul_ne_zero hd0 hk h'.symm
 let S:=univ.filter fun i=>b i≠0
 have hS:S.Nonempty:=⟨k,mem_filter.mpr ⟨mem_univ _,hbk⟩⟩
 let r:=S.sup fun i=>(b i).natDegree
 obtain⟨i,hi,hr⟩:=exists_mem_eq_sup S hS fun i=>(b i).natDegree
 have hu:∀l,(b l).natDegree≤r:=by
  intro l
  by_cases h:b l=0
  · simp[h]
  exact le_sup (f:=fun i=>(b i).natDegree) (mem_filter.mpr ⟨mem_univ _,h⟩)
 have hz:∀j l:ℕ, ∑i,algebraMap (Polynomial L) BaseField (b i)•slice (f i) j l=0:=by
  intro j l
  have h':=congrFun (congrFun hc j) l
  simp only[Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] at h'
  simp_rw [hb,mul_smul]
  rw[←Finset.smul_sum,h',smul_zero]
 have he:=ht _ (relation hf b hu hz) i
 change r=_ at hr
 rw[hr,Polynomial.coeff_natDegree,Polynomial.leadingCoeff_eq_zero] at he
 exact(mem_filter.mp hi).2 he
end
end Atlas71.Physical
end
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical
open Koala7000.Plucker
open Koala6971.Order2 (Source2)
open Koala7000.FloorBeforeFrob (Poly5 sourceToPoly5)
open Koala7000.IsolatedJet22J (BaseField)
open K1 (I K p)
open K1_14 (L)
open K1_14_1 (PoleData CRTLift)
open Module Finset
variable{h i j:ℕ}{U:Submodule L Source2}

/- AtlasLayers71 -/
section
instance finite_layer (U:Submodule L Source2) (h i:ℕ):Module.Finite L (layer U h i):=by
 unfold layer
 have hf:Module.Finite L (TriWeightedAmbient 88021 28892 28892 (28892/2) 3611999
  277199 (131071+h) (horizon h-i)):=(triWeightedAmbient_finite_and_finrank 88021 28892 28892 (28892/2) 3611999
  277199 (131071+h) (horizon h-i)).1
 exact Submodule.finiteDimensional_of_le (K:=L) (V:=Source2)
  (S₂:=TriWeightedAmbient 88021 28892 28892 (28892/2) 3611999 277199 (131071+h) (horizon h-i)) inf_le_left
theorem layer_le(hij:i≤j):layer U h j≤layer U h i:=by
 exact inf_le_inf_right _ (down_amb (Nat.sub_le_sub_left hij _))
theorem vanish(U:Submodule L Source2)(h:ℕ):layer U h (horizon h)= ⊥ := by
 apply le_bot_iff.mp
 intro P hp
 apply(Submodule.mem_bot _).mpr
 have ht:=hp.1
 rw[Nat.sub_self] at ht
 exact empty_amb (by omega) ht
def drop(U:Submodule L Source2)(h i:ℕ):=
 finrank L (layer U h i)-finrank L (layer U h (i+1))
theorem drops(U:Submodule L Source2)(h n:ℕ):
  (∑i∈range n,drop U h i)+finrank L (layer U h n)=finrank L (layer U h 0):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[sum_range_succ,add_assoc,drop,Nat.sub_add_cancel,ih]
  exact Submodule.finrank_mono (layer_le (Nat.le_succ _))
theorem full_sum(U:Submodule L Source2)(h:ℕ):
  ∑i∈range (horizon h),drop U h i=finrank L (layer U h 0):=by
 have hx:=drops U h (horizon h)
 rw[vanish,finrank_bot,add_zero] at hx
 exact hx
theorem split_basis{E M:Type} [Field E][AddCommGroup M][Module E M]
  (V W:Submodule E M)[Module.Finite E V]:
  ∃(n:ℕ) (f:Fin n→M),
   finrank E V=finrank E ↥(V⊓W)+n ∧
   (∀i,f i∈V)∧ ∀c:Fin n→E,(∑i,c i•f i)∈W→ ∀i,c i=0:=by
 let T:=W.comap V.subtype
 obtain⟨C,hc⟩:=T.exists_isCompl
 have hz:=(Submodule.equivMapOfInjective V.subtype V.subtype_injective T).finrank_eq
 dsimp only[T] at hz
 rw[Submodule.map_comap_subtype] at hz
 let b:=finBasis E C
 let f:=fun i=>V.subtype (C.subtype (b i))
 have hf:∀i,f i∈V:=fun _=>Subtype.property _
 refine⟨finrank E C,f,?_,hf,?_⟩
 · rw[←hz]
   exact(Submodule.finrank_add_eq_of_isCompl hc).symm
 intro c he
 apply Fintype.linearIndependent_iff.mp b.linearIndependent c
 apply C.subtype_injective
 rw[map_zero]
 apply Submodule.disjoint_def.mp hc.disjoint _ _ (Subtype.property _)
 change V.subtype (C.subtype _)∈W
 simp only[map_sum,map_smul]
 exact he
theorem choose_layer(hi:i<horizon h):
  ∃f:Fin (drop U h i)→ Source2,(∀a,f a∈layer U h i) ∧
   LinearIndependent BaseField (fun a (j l:ℕ)=>slice (f a) j l):=by
 let W:=horizon h-(i+1)
 let T:=Amb 88021 28892 3611999 277199 (131071+h)
 have le:layer U h i≤T (W+1):=by
  rw[show W+1=horizon h-i by unfold W;omega]
  exact inf_le_left
 obtain⟨n,f,hn,hf,ht⟩:=split_basis (E:=L) (M:=Source2) (layer U h i) (T W)
 have li:=free_layer (fun a=>le (hf a)) ht
 have eq:layer U h i⊓T W=layer U h (i+1):=by
  apply le_antisymm
  · exact fun _ h=>⟨h.2,h.1.2⟩
  · exact le_inf (layer_le (Nat.le_succ _)) inf_le_left
 rw[eq] at hn
 rw[show drop U h i=n by unfold drop;omega]
 exact⟨f,hf,li⟩
end

/- AtlasCap71 -/
section
open Koala6971.Order2 (grade2 jetOrder2 coeffAt2)
open Koala7000.TriNodeRank (triCount)
open scoped Classical
theorem raw_bound{D w A B k W n:ℕ}{f:Fin n→ Source2}
  (hf:∀a,f a∈Amb D w A B k (W+1))
  (ht:∀c:Fin n→ L,(∑i,c i•f i)∈Amb D w A B k W→ ∀i,c i=0):
  n≤triCount D w w (w/2)*((A+1)*(B+1)):=by
 let E:=triSupportFinset D w w (w/2)
 let G:Fin n→(↥E×Fin (A+1)×Fin (B+1))→ L:=fun a x=>
  coeffAt2 (f a) x.1.val (W+jetOrder2 x.1.val-grade2 x.1.val*k)
   (Finsupp.single 0 x.2.1.val+Finsupp.single 1 x.2.2.val)
 have li:LinearIndependent L G:=by
  rw[Fintype.linearIndependent_iff]
  intro c hc
  apply ht
  intro x j u hn
  rw[read_sum]
  by_cases hall:∀a,coeffAt2 (f a) x j u=0
  · simp[hall]
  push Not at hall
  obtain⟨a,ha⟩:=hall
  obtain⟨h₀,h₁,hj⟩:=tag_right (hf a) ha hn
  have he:triWeightedEligible D w w (w/2) A B k (W+1) x j u:=
   by by_contra h;exact ha (hf a _ _ _ h)
  have hx:x∈E:=mem_triSupportFinset.mpr he.1
  have hu:Finsupp.single (0:Fin 2) (u 0)+Finsupp.single 1 (u 1)=u:=by
   ext i;fin_cases i<;>simp
  have hi:=congrFun hc (⟨x,hx⟩,⟨u 0,by omega⟩,⟨u 1,by omega⟩)
  simp only[Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,G,hu,smul_eq_mul,
   show W+jetOrder2 x-grade2 x*k=j by omega] at hi
  exact hi
 simpa only[finrank_pi,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,E,
  card_triSupportFinset] using li.fintype_card_le_finrank
theorem drop_cap(hi:i<horizon h):6*drop U h i≤denominator:=by
 let W:=horizon h-(i+1)
 let T:=Amb 88021 28892 3611999 277199 (131071+h)
 have le:layer U h i≤T (W+1):=by
  rw[show W+1=horizon h-i by unfold W;omega]
  exact inf_le_left
 obtain⟨n,f,hn,hf,ht⟩:=split_basis (E:=L) (M:=Source2) (layer U h i) (T W)
 have li:=raw_bound (fun a=>le (hf a)) ht
 have eq:layer U h i⊓T W=layer U h (i+1):=by
  apply le_antisymm
  · exact fun _ h=>⟨h.2,h.1.2⟩
  · exact le_inf (layer_le (Nat.le_succ _)) inf_le_left
 rw[eq] at hn
 rw[show drop U h i=n by unfold drop;omega]
 have he:triCount 88021 28892 28892 (28892/2)=15356474362984:=by
  exact_mod_cast count
 rw[he] at li
 unfold denominator
 omega
end
end Atlas71.Physical
end
end

/- AtlasSupply71 -/
section
set_option maxHeartbeats 1550000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical
open Koala6971.Order2 (Source2)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData CRTLift nodeL)
open K1_13 (OrderAt)
open Koala7054.Contact (two_order specialize mixed)
open Module Finset
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable{r:I→K}{g F:Decoders}{t:Finset K}{B V:Polynomial K}
variable{a h:ℕ}{w:K}{U:Submodule L Source2}
structure Supply(g:Decoders) (w:K) (t:Finset K) (h:ℕ) (U:Submodule L Source2):Prop where
 lo:980≤h
 hi:h≤5433
 rank:Atlas71.Crop.mass h≤(finrank L (layer U h 0):ℤ)
 contact:∀i<horizon h, ∀P∈layer U h i, ∀z∈t,
  ∀a b m:ℕ,(45478+h)*m+3*h*(a+b)≤ i →
   OrderAt (specialize (mixed a b P) (z-w)) (liftPoly (g z)) (m+1)
def levelRank(U:Submodule L Source2)(h i:ℕ):ℚ:=
 6*(drop U h i:ℚ)/denominator
def Supply.layers(s:Supply g w t h U)(M:ℕ)
  (hl:M*denominator*(3*h*88024)≤100000000*6*finrank L (layer U h 0)):
  Iris71.Layers (M/100000000:ℚ) where
 n:=horizon h
 scale:=(3*h*88024:ℕ)
 R:=levelRank U h
 pos:=by
  exact_mod_cast (show 0<3*h*88024 by have:=s.lo;omega)
 lower:=fun i _=>by unfold levelRank;positivity
 upper:=by
  intro i hi
  have hd:0<(denominator:ℚ):=by exact_mod_cast (show 0<denominator by decide)
  apply(div_le_iff₀ hd).mpr
  rw[one_mul]
  exact_mod_cast drop_cap (U:=U) hi
 total:=by
  have hd:0<(denominator:ℚ):=by exact_mod_cast (show 0<denominator by decide)
  unfold levelRank
  rw[←Finset.sum_div,←Finset.mul_sum,←Nat.cast_sum,full_sum]
  apply(le_div_iff₀ hd).mpr
  have hq:=(Nat.cast_le (α:=ℚ)).mpr hl
  push_cast at hq ⊢
  linarith only[hq]
def Supply.first(s:Supply g w t h U):Iris71.Layers (12238600/100000000:ℚ):=
 s.layers 12238600 (Atlas71.Crop.level880 s.lo s.rank)
def Supply.second(s:Supply g w t h U)(h':1515≤h):
  Iris71.Layers (14194000/100000000:ℚ):=
 s.layers 14194000 (Atlas71.Crop.level1080 h' s.rank)
end Atlas71.Physical
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

/- AtlasPack71 -/
/- Transport lemmas adapted from FiveBase7044, LiftPack7049 and LiftHasse7049. -/
section
noncomputable section
namespace Atlas71.Physical
open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4)
open Koala7000.FloorBeforeFrob (Poly5 hasseZ5 hasseZ4 coeff_hasseZ5 coeff_hasseZ4
 hasseZ4_zero hasseZ5_add)
open Koala7000.Bezout3Cap (emb45Exp emb45Exp_apply_castSucc emb45Exp_apply_last)
open Koala7014.Bezout4Cap (HasCap4)
open scoped Classical
abbrev Jets5:=MvPolynomial (Fin 5) BaseField
variable{d t u w a b:ℕ}{F:Poly5}
def pack(K:Type*)[Field K]:
  Polynomial (MvPolynomial (Fin 4) K) ≃ₐ[K] MvPolynomial (Fin 5) K:=
 let j:MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 5) K:=MvPolynomial.rename Fin.castSucc
 AlgEquiv.ofAlgHom
  (Polynomial.eval₂AlgHom j (MvPolynomial.X 4) (fun _=>Commute.all _ _))
  (MvPolynomial.aeval ![Polynomial.C (MvPolynomial.X 0),Polynomial.C (MvPolynomial.X 1),
   Polynomial.C (MvPolynomial.X 2),Polynomial.C (MvPolynomial.X 3),Polynomial.X])
  (by apply MvPolynomial.algHom_ext;intro i;fin_cases i<;>simp[j])
  (by
   apply Polynomial.algHom_ext'
   · apply MvPolynomial.algHom_ext;intro i;fin_cases i<;>simp[j]
   · simp)
lemma pack_C{K:Type*} [Field K](p:MvPolynomial (Fin 4) K):
  pack K (Polynomial.C p)=MvPolynomial.rename Fin.castSucc p:=by simp[pack]
lemma pack_X{K:Type*} [Field K]:
  pack K Polynomial.X=MvPolynomial.X 4:=by simp[pack]
lemma box5(hf:F.natDegree≤b∧ ∀i,HasCap4 (F.coeff i) ((d,t,u,w),a)){r:Fin 5 →₀ ℕ}
  (hr:r∈(pack BaseField F).support):
  r 0+r 1+r 2≤d∧r 2≤u∧r 1+2*r 2≤w∧r 3≤a∧r 4≤b:=by
 rw[F.as_sum_range_C_mul_X_pow,map_sum] at hr
 obtain⟨i,hi,hr⟩:=Finset.mem_biUnion.mp (MvPolynomial.support_sum hr)
 rw[map_mul,map_pow,pack_C,pack_X,MvPolynomial.X_pow_eq_monomial] at hr
 obtain⟨s,hs,l,hl,rfl⟩:=Finset.mem_add.mp (MvPolynomial.support_mul _ _ hr)
 have he:l=Finsupp.single (4:Fin 5) i:=by
  simpa[MvPolynomial.support_monomial] using hl
 subst l
 have hd:i≤b:=Nat.le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hf.1
 rw[MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 4)] at hs
 obtain⟨k,hk,rfl⟩:=Finset.mem_image.mp hs
 have h:=hf.2 i _ hk
 have hh:∀j:Fin 4,(emb45Exp k+Finsupp.single (4:Fin 5) i) j.castSucc=k j:=by
  intro j
  rw[Finsupp.add_apply,emb45Exp_apply_castSucc,Finsupp.single_eq_of_ne (show j.castSucc≠(4:Fin 5) from Fin.castSucc_ne_last j),add_zero]
 have hj:(emb45Exp k+Finsupp.single (4:Fin 5) i) 4=i:=by
  rw[Finsupp.add_apply,emb45Exp_apply_last,Finsupp.single_eq_same,zero_add]
 let x:=emb45Exp k+Finsupp.single (4:Fin 5) i
 change x (0:Fin 4).castSucc+x (1:Fin 4).castSucc+x (2:Fin 4).castSucc≤d ∧
  x (2:Fin 4).castSucc≤u∧x (1:Fin 4).castSucc+2*x (2:Fin 4).castSucc≤w ∧
  x (3:Fin 4).castSucc≤a∧x 4≤b
 dsimp only[x]
 simp only[hh,hj]
 exact⟨h.2.2.2.2,h.2.1,h.2.2.2.1,h.1,hd⟩
lemma pd_last(f:Poly4):pderiv 4 (rename Fin.castSucc f)=0:=by
 induction f using MvPolynomial.induction_on with
 | C c=>simp
 | add f g hf hg=>rw[map_add,map_add,hf,hg,add_zero]
 | mul_X f i hf=>
  rw[map_mul,rename_X,Derivation.leibniz,hf,pderiv_X_of_ne (show i.castSucc≠(4:Fin 5) from Fin.castSucc_ne_last i)]
  simp
lemma pack_v(F:Poly5):
  pderiv 4 (pack BaseField F)=pack BaseField (Polynomial.derivative F):=by
 induction F using Polynomial.induction_on' with
 | add f g hf hg=>rw[map_add,map_add,hf,hg,map_add,map_add]
 | monomial n a=>
  rw[←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.derivative_C_mul,
   Polynomial.derivative_X_pow,map_mul,map_pow,pack_C,pack_X,Derivation.leibniz,
   pd_last,pderiv_pow,pderiv_X_self]
  simp[pack_C,pack_X]
lemma zstep(i:ℕ)(q:Poly4):
  pderiv 3 (hasseZ4 i q)=(↑(i+1:ℕ):Poly4)*hasseZ4 (i+1) q:=by
 ext m
 rw[coeff_pderiv,coeff_hasseZ4,←map_natCast (MvPolynomial.C:BaseField →+* Poly4),
  coeff_C_mul,coeff_hasseZ4,add_assoc,←Finsupp.single_add,add_comm 1 i,
  Finsupp.add_apply,Finsupp.single_eq_same,add_assoc,add_comm 1 i,←add_assoc]
 have he:(m 3+1)*(m 3+i+1).choose i =
   (m 3+i+1).choose (i+1)*(i+1):=by
  have h1:=Nat.add_one_mul_choose_eq (m 3+i) i
  have h2:=Nat.choose_mul_succ_eq (m 3+i) i
  rw[show m 3+i+1-i=m 3+1 by omega] at h2
  rw[←h1,mul_comm, ←h2,mul_comm]
 have he':=congrArg (fun n:ℕ=>(n:BaseField)) he
 simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_one] at he'
 rw[Nat.cast_add,Nat.cast_one]
 linear_combination (q.coeff (m+Finsupp.single 3 (i+1)))*he'
lemma slice_mono(a:Poly4)(n i:ℕ):
  hasseZ5 i (Polynomial.monomial n a)=Polynomial.monomial n (hasseZ4 i a):=by
 apply Polynomial.ext
 intro k
 rw[coeff_hasseZ5,Polynomial.coeff_monomial,Polynomial.coeff_monomial]
 simp only[Finsupp.single_apply];split<;>simp
lemma pack_z(i:ℕ)(H:Poly5):pderiv 3 (pack BaseField (hasseZ5 i H)) =
  (i+1)•pack BaseField (hasseZ5 (i+1) H):=by
 induction H using Polynomial.induction_on' with
 | add f g hf hg=>rw[hasseZ5_add,map_add,map_add,hf,hg,hasseZ5_add,map_add];simp only[nsmul_eq_mul,mul_add]
 | monomial n a=>
  rw[slice_mono,slice_mono,←Polynomial.C_mul_X_pow_eq_monomial,
   ←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,pack_C,pack_X,Derivation.leibniz,
   pderiv_pow,pderiv_X_of_ne (by decide:(4:Fin 5)≠3)]
  have h:=pderiv_rename (Fin.castSucc_injective 4) 3 (hasseZ4 i a)
  change pderiv 3 (rename Fin.castSucc (hasseZ4 i a))=_ at h
  rw[h,zstep,map_mul,map_natCast,map_mul,map_pow,pack_C,pack_X,nsmul_eq_mul]
  simp only[smul_eq_mul]
  ring
lemma pack_z_iter(i:ℕ)(H:Poly5):(pderiv 3)^[i] (pack BaseField H) =
  i.factorial•pack BaseField (hasseZ5 i H):=by
 induction i with
 | zero=>
  have h:hasseZ5 0 H=H:=by ext j;rw[coeff_hasseZ5,hasseZ4_zero]
  simp[h]
 | succ i ih=>
  rw[Function.iterate_succ_apply',ih,map_nsmul,pack_z,smul_smul,Nat.factorial_succ,mul_comm]
lemma pack_v_iter(j:ℕ)(H:Poly5):(pderiv 4)^[j] (pack BaseField H) =
  j.factorial•pack BaseField (Polynomial.hasseDeriv j H):=by
 have h:(pderiv 4)^[j] (pack BaseField H)=pack BaseField ((Polynomial.derivative)^[j] H):=by
  induction j with
  | zero=>rfl
  | succ j ih=>rw[Function.iterate_succ_apply',ih,pack_v,Function.iterate_succ_apply']
 rw[h,←Polynomial.factorial_smul_hasseDeriv]
 change pack BaseField (j.factorial•Polynomial.hasseDeriv j H)=_
 rw[map_nsmul]
end Atlas71.Physical
end
end

/- AtlasEntry71 -/
/- Physical derivative transport adapted from FullDecay7054 and FullTransport7054. -/
section
namespace Atlas71.Physical
open Koala7054.Contact
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
 polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
 residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
 hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2
 physical2 evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2
 seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
 triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable{R:Type} [CommRing R]{ι:Type}
open K1_13 (Geom Row jet OrderAt atJet shiftJet)
open Koala7000.IsolatedJet22J (BaseField Poly4)
open Koala7000.FloorBeforeFrob (sourceToPoly5 sourceToPoly5_hasseZ sourceToPoly5_hasseV
 seedToPoly5 polySeedToPoly5 hasseZ5)
variable{P:Source2}{z:K}{h a b d m n e:ℕ}{σ:Polynomial K}
private def shiftMap(S:Polynomial Geom):Row 3 →+* Row 3:=
 MvPolynomial.eval₂Hom MvPolynomial.C
  (fun i=>MvPolynomial.X i+MvPolynomial.C (jet S i))
private theorem shift_partial(S:Polynomial Geom)(i:Fin 3)(P:Row 3):
  shiftJet (MvPolynomial.pderiv i P) S=MvPolynomial.pderiv i (shiftJet P S):=by
 classical
 change shiftMap S (MvPolynomial.pderiv i P)=MvPolynomial.pderiv i (shiftMap S P)
 induction P using MvPolynomial.induction_on with
 | C c=>simp[shiftMap]
 | add P Q hP hQ=>simp[map_add,hP,hQ]
 | mul_X P j ih=>
  rw[MvPolynomial.pderiv_mul,map_add,map_mul,map_mul,ih,map_mul,
   MvPolynomial.pderiv_mul]
  by_cases hj:j=i
  · subst j
    simp[shiftMap,map_add]
  · simp[shiftMap,map_add,MvPolynomial.pderiv_X_of_ne hj]
private theorem atJet_eq_shift_constant(P:Row 3)(S:(Polynomial Geom)):
  atJet P S=(shiftJet P S).coeff 0:=by
 let f:=MvPolynomial.C (σ:=Fin 3) (R:=(Polynomial Geom))
 let g:Fin 3→Row 3:=fun i=>MvPolynomial.X i+MvPolynomial.C (jet S i)
 change (MvPolynomial.eval (jet S)) P =
  (MvPolynomial.constantCoeff.comp (MvPolynomial.eval₂Hom f g)) P
 congr 1
 ext<;>simp[f,g]
theorem orderAt_vanishes{P:Row 3}{S:(Polynomial Geom)}{l:ℕ}
  (hl:0<l)(h:OrderAt P S l):atJet P S=0:=by
 rw[atJet_eq_shift_constant]
 by_contra he
 have h0:=h 0 (MvPolynomial.mem_support_iff.mpr he)
 simp at h0
 omega
lemma step_vanish(i:Fin 3){T:Row 3}{S:Polynomial Geom}
  (h:OrderAt T S (m+1)):OrderAt (MvPolynomial.pderiv i T) S m:=by
 intro t ht
 rw[shift_partial,MvPolynomial.mem_support_iff,MvPolynomial.coeff_pderiv] at ht
 have ht':(shiftJet T S).coeff (t+Finsupp.single i 1)≠0:=
  fun hz=>ht (by simp[hz])
 have hl:=h _ (MvPolynomial.mem_support_iff.mpr ht')
 rw[Finsupp.sum_add_index' (by simp) (by simp),Finsupp.sum_single_index (by simp)] at hl
 omega
lemma row_partial(P:Source2)(i:Fin 3)(z:K):
  specialize (MvPolynomial.pderiv i P) z=MvPolynomial.pderiv i (specialize P z):=by
 unfold specialize
 induction P using MvPolynomial.induction_on with
 | C c=>simp
 | add f g hf hg=>rw[map_add,map_add,map_add,map_add,hf,hg]
 | mul_X f j ih=>
  rw[MvPolynomial.pderiv_mul,map_add,map_mul,map_mul,ih,map_mul,MvPolynomial.pderiv_mul]
  by_cases hj:j=i
  · subst j;simp
  · simp[MvPolynomial.pderiv_X_of_ne hj]
lemma zero_at(P:Source2)(z:K)(σ:Polynomial K)
  (h:OrderAt (specialize P z) (liftPoly σ) 1):evalAt2 P z σ=0:=by
 have h0:=orderAt_vanishes (by decide) h
 rwa[atJet_eq] at h0
abbrev entry(P:Source2):Jets5:=pack BaseField (sourceToPoly5 P)
lemma label_z(P:Source2):
  MvPolynomial.pderiv 3 (entry P)=entry (src 0 P):=by
 have h:=pack_z_iter 1 (sourceToPoly5 P)
 rw[←sourceToPoly5_hasseZ,hasse_seed] at h
 simpa[entry] using h
lemma label_v(P:Source2):
  MvPolynomial.pderiv 4 (entry P)=entry (src 1 P):=by
 have h:=pack_v_iter 1 (sourceToPoly5 P)
 rw[←sourceToPoly5_hasseV,hasse_seed] at h
 simpa[entry] using h
def head3(i:Fin 3):Fin 5:=i.castSucc.castSucc
lemma on_seed(i:Fin 3)(u:SeedPoly):
  MvPolynomial.pderiv (head3 i) (pack BaseField (seedToPoly5 u))=0:=by
 induction u using MvPolynomial.induction_on with
 | C c=>simp[seedToPoly5,pack_C]
 | add f g hf hg=>rw[map_add,map_add,map_add,hf,hg,add_zero]
 | mul_X f j hf=>
  have he:MvPolynomial.pderiv (head3 i) (pack BaseField (seedToPoly5 (MvPolynomial.X j)))=0:=by
   fin_cases j<;>fin_cases i <;>
    simp[seedToPoly5,pack_X,pack_C,head3,MvPolynomial.pderiv_X]
  rw[map_mul,map_mul,MvPolynomial.pderiv_mul,hf,he]
  simp
lemma on_coefficient(i:Fin 3)(v:Polynomial SeedPoly):
  MvPolynomial.pderiv (head3 i) (pack BaseField (polySeedToPoly5 v))=0:=by
 induction v using Polynomial.induction_on' with
 | add f g hf hg=>rw[map_add,map_add,map_add,hf,hg,add_zero]
 | monomial m r=>
  have hc:polySeedToPoly5 (Polynomial.C r)=seedToPoly5 r:=by simp[polySeedToPoly5]
  have hx:polySeedToPoly5 Polynomial.X =
    Polynomial.C (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X)):=
   by simp[polySeedToPoly5]
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,hc,hx,map_mul,map_pow,
   MvPolynomial.pderiv_mul,on_seed,pack_C]
  simp[MvPolynomial.pderiv_pow]
lemma head_entry(j:Fin 3):entry (MvPolynomial.X j)=MvPolynomial.X (head3 j):=by
 fin_cases j<;>simp[entry,head3,sourceToPoly5,pack_C]
lemma head_partial(i:Fin 3)(P:Source2):
  MvPolynomial.pderiv (head3 i) (entry P)=entry (MvPolynomial.pderiv i P):=by
 induction P using MvPolynomial.induction_on with
 | C r=>simpa[entry,sourceToPoly5] using on_coefficient i r
 | add f g hf hg=>
  unfold entry at *
  rw[map_add,map_add,map_add,map_add,map_add,map_add,hf,hg]
 | mul_X f j hf=>
  have he:MvPolynomial.pderiv (head3 i) (entry (MvPolynomial.X j)) =
    entry (MvPolynomial.pderiv i (MvPolynomial.X j)):=by
   rw[head_entry]
   by_cases h:j=i
   · subst j;simp[entry]
   have hj:head3 j≠head3 i:=fun eq=>h (Fin.castSucc_injective 3 (Fin.castSucc_injective 4 eq))
   rw[MvPolynomial.pderiv_X_of_ne h,MvPolynomial.pderiv_X_of_ne hj]
   simp[entry]
  unfold entry at *
  rw[map_mul,map_mul,MvPolynomial.pderiv_mul,hf,he,MvPolynomial.pderiv_mul,map_add,
   map_add,map_mul,map_mul,map_mul,map_mul]
end
end Atlas71.Physical
end
end

/- AtlasPhysicalEntry71 -/
section
set_option maxHeartbeats 1450000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Physical
open Koala7054.Contact
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
 polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
 residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
 hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2
 physical2 evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2
 seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
 triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable{R:Type} [CommRing R]{ι:Type}
open K1_13 (Geom Row jet OrderAt atJet shiftJet)
open Koala7000.IsolatedJet22J (BaseField Poly4)
open Koala7000.FloorBeforeFrob (sourceToPoly5 sourceToPoly5_hasseZ sourceToPoly5_hasseV
 seedToPoly5 polySeedToPoly5 hasseZ5)
variable{P:Source2}{z:K}{h a b d m n e:ℕ}{σ:Polynomial K}
open Koala73.Slices Koala73.Slices.Orbit
open Koala7000.FloorBeforeFrob (coeff_zCoeff sourceToPoly5_caps)
open Iris71.Geo (slots physicalPoint)
variable{U:Submodule L Source2}{i:ℕ}
theorem entry_independent{f:Fin n→ Source2}
  (hf:LinearIndependent BaseField (fun a (j l:ℕ)=>slice (f a) j l)):
  LinearIndependent BaseField (entry ∘ f):=by
 rw[Fintype.linearIndependent_iff] at hf ⊢
 intro c hc
 have he:=congrArg (pack BaseField).symm hc
 simp only[map_sum,map_smul,Function.comp_apply,entry,AlgEquiv.symm_apply_apply,map_zero] at he
 apply hf
 funext j l
 ext u
 simp only[Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,MvPolynomial.coeff_sum,
  MvPolynomial.coeff_smul,slice,coeff_zCoeff,Finsupp.zero_apply,AddMonoidAlgebra.coeff_zero]
 split_ifs with hu
 · have h':=congrArg (fun F:Koala7000.FloorBeforeFrob.Poly5=>
    (F.coeff l).coeff (u+Finsupp.single (3:Fin 4) j)) he
   simpa only[Polynomial.finsetSum_coeff,Polynomial.coeff_smul,MvPolynomial.coeff_sum,
    MvPolynomial.coeff_smul,Polynomial.coeff_zero,Finsupp.zero_apply,AddMonoidAlgebra.coeff_zero] using h'
 · simp
theorem entry_box(hp:P∈layer U h i):
  entry P∈boxSpace slots BaseField 88021 28892 ![3611999,277199]:=by
 have hh:=sourceToPoly5_caps (triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ hp.1)
 apply(mem_restrictSupport_iff _).mpr
 intro r hr
 obtain⟨hd,_,hw,ha,hb⟩:=box5 (d:=88021) (w:=28892) (t:=28892)
  (u:=28892/2) (a:=3611999) (b:=277199) hh hr
 refine⟨hd,hw,?_⟩
 intro j;fin_cases j
 · exact ha
 · exact hb
abbrev emb:=algebraMap (Polynomial L) BaseField
theorem eval_seed_at(u:SeedPoly)(v:L)(n:ℕ)(a b c:BaseField):
  MvPolynomial.aeval ![a,b,c,emb (Polynomial.C v),(emb (Polynomial.C v))^n]
   (pack BaseField (seedToPoly5 u)) =
   emb (Polynomial.C (MvPolynomial.aeval (R:=L) ![v,v^n] u)):=by
 induction u using MvPolynomial.induction_on with
 | C x=>simp[seedToPoly5,pack_C,emb]
 | add f j hf hj=>simp only[map_add,hf,hj]
 | mul_X f j hf=>
  rw[map_mul,map_mul,map_mul,hf,map_mul,map_mul,map_mul]
  congr 1
  fin_cases j<;>simp[seedToPoly5,pack_C,pack_X]
theorem eval_seed(g:Decoders)(w z:K)(u:SeedPoly):
  aeval (physicalPoint g w z) (pack BaseField (seedToPoly5 u)) =
   emb (Polynomial.C (evalSeedAt (z-w) u)):=by
 have hh:=eval_seed_at u (algebraMap K L (z-w)) p
  (emb (liftPoly (g z))) (emb (liftPoly (g z)).derivative)
  (emb (Polynomial.hasseDeriv 2 (liftPoly (g z))))
 unfold physicalPoint evalSeedAt seedPair
 rw[show Iris71.Geo.p7000=p by rfl]
 exact hh
theorem eval_coefficient(g:Decoders)(w z:K)(u:Polynomial SeedPoly):
  aeval (physicalPoint g w z) (pack BaseField (polySeedToPoly5 u)) =
   emb (u.map (evalSeedAt (z-w))):=by
 induction u using Polynomial.induction_on' with
 | add f j hf hj=>simp only[map_add,hf,hj,Polynomial.map_add]
 | monomial n r=>
  have hc:polySeedToPoly5 (Polynomial.C r)=seedToPoly5 r:=by simp[polySeedToPoly5]
  have hx:polySeedToPoly5 Polynomial.X =
    Polynomial.C (MvPolynomial.C (emb Polynomial.X)):=by simp[polySeedToPoly5,emb]
  rw[←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,hc,hx,map_mul,map_pow,
   map_mul,map_pow,eval_seed,pack_C,rename_C,MvPolynomial.aeval_C,Polynomial.map_mul,Polynomial.map_pow,
   Polynomial.map_X,Polynomial.map_C,map_mul,map_pow]
  rfl
theorem eval_entry(g:Decoders)(w z:K)(P:Source2):
  aeval (physicalPoint g w z) (entry P)=emb (evalAt2 P (z-w) (g z)):=by
 induction P using MvPolynomial.induction_on with
 | C c=>
  rw[Koala6971.Order2.evalAt2_C]
  simpa only[entry,sourceToPoly5,MvPolynomial.eval₂Hom_C] using eval_coefficient g w z c
 | add f j hf hj=>simp only[entry,map_add,Koala6971.Order2.evalAt2_add] at *;rw[hf,hj]
 | mul_X f j hf=>
  rw[Koala6971.Order2.evalAt2_mul,map_mul]
  have h:entry (f*MvPolynomial.X j)=entry f*entry (MvPolynomial.X j):=by simp[entry]
  rw[h,map_mul,hf,head_entry,MvPolynomial.aeval_X]
  congr 1
  fin_cases j<;>simp[physicalPoint,head3,evalAt2,hasse2,emb]
end
end Atlas71.Physical
end
section
set_option maxHeartbeats 1250000

/- AtlasContact71 -/
section
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical
open Atlas71.Multi Koala73.Geometry MvPolynomial
open Koala7054.Contact (specialize mixed seed_comm src)
open Koala7000.IsolatedJet22J (BaseField p7000)
open Koala6971.Order2 (Source2)
open K1_13 (OrderAt)
open K1_14 (L liftPoly)
open K1 (K)
open Iris71.Geo (physicalPoint)
open Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable{h i m a b:ℕ}{U:Submodule L Source2}{P:Source2}
variable{g:Decoders}{t:Finset K}{w z:K}{d:Fin 5 →₀ ℕ}
def headSize(d:Fin 5 →₀ ℕ):=d 0+d 1+d 2
def tailSize(d:Fin 5 →₀ ℕ):=d 3+d 4
theorem remove_support{x:Fin 5→BaseField}{j:Fin 5}{F:Jets5}
  (hd:d∈(around x F).support)(hp:0<d j)(hc:d j<p7000):
  d-Finsupp.single j 1∈(around x (pderiv j F)).support:=by
 rw[around_partial]
 exact support_remove hd hp fun hh=>(not_le.mpr hc)
  (Nat.le_of_dvd hp ((CharP.cast_eq_zero_iff BaseField p7000 _).mp hh))
theorem jet_support(hz:tailSize d=0)(he:headSize d=m)(hm:m<p7000)
  (ho:OrderAt (specialize P (z-w)) (liftPoly (g z)) (m+1))
  (hd:d∈(around (physicalPoint g w z) (entry P)).support):False:=by
 induction m generalizing P d with
 | zero=>
  have h₀:d=0:=by
   unfold headSize at he
   unfold tailSize at hz
   ext j
   have:j=0∨j=1∨j=2∨j=3∨j=4:=by omega
   rcases this with rfl|rfl|rfl|rfl|rfl<;>simp only[Finsupp.zero_apply]<;>omega
  rw[h₀,mem_support_iff,around_eval,eval_entry,zero_at P (z-w) (g z) ho,map_zero] at hd
  exact hd rfl
 | succ m ih=>
  have hex:∃j:Fin 3,0<d (head3 j):=by
   unfold headSize at he
   have:0<d 0∨0<d 1∨0<d 2:=by omega
   rcases this with h|h|h
   · exact⟨0,h⟩
   · exact⟨1,h⟩
   · exact⟨2,h⟩
  obtain⟨j,hj⟩:=hex
  have h₀:head3 j=0∨head3 j=1∨head3 j=2:=by
   fin_cases j<;>decide
  have hc:d (head3 j)<p7000:=by
   unfold headSize at he;rcases h₀ with h|h|h<;>rw[h]<;>omega
  have hd':=remove_support hd hj hc
  rw[head_partial] at hd'
  refine ih ?_ ?_ (by omega) ?_ hd'
  · rcases h₀ with h|h|h<;>simpa[tailSize,h] using hz
  · unfold headSize at he
    rcases h₀ with h|h|h<;>rw[h] at hj<;>simp[headSize,h]<;>omega
  · rw[row_partial]
    exact step_vanish _ ho
theorem z_mixed(P:Source2)(a b:ℕ):
  pderiv 3 (entry (mixed a b P))=entry (mixed (a+1) b P):=by
 rw[label_z,Koala7054.Contact.mixed,Koala7054.Contact.mixed,(seed_comm 0 1).iterate_right b _,Function.iterate_succ_apply']
theorem v_mixed(P:Source2)(a b:ℕ):
  pderiv 4 (entry (mixed a b P))=entry (mixed a (b+1) P):=by
 rw[label_v,Koala7054.Contact.mixed,Koala7054.Contact.mixed,Function.iterate_succ_apply']
theorem Supply.tag_support(s:Supply g w t h U)(hi:i<horizon h)(hp:P∈layer U h i)
  (hz:z∈t)(ht:tailSize d=m)
  (hm:(45478+h)*headSize d+3*h*(m+a+b)≤ i)
  (hd:d∈(around (physicalPoint g w z) (entry (mixed a b P))).support):False:=by
 have hx:i<6*p7000:=hi.trans (small_height s.hi)
 have hh:6≤3*h:=by have:=s.lo;omega
 induction m generalizing a b d with
 | zero=>
  have hm':headSize d<p7000:=by
   have h₀:=Nat.mul_le_mul_right (headSize d) (by omega:6≤45478+h)
   omega
  exact jet_support ht rfl hm' (s.contact i hi P hp z hz a b _ (by simpa using hm)) hd
 | succ m ih=>
  have hc:m+1<p7000:=by
   have h₀:=Nat.mul_le_mul_left (3*h) (by omega:m+1≤ m+1+a+b)
   have h₁:=Nat.mul_le_mul_right (m+1) hh
   omega
  unfold tailSize at ht
  by_cases hz₃:0<d 3
  · have hd':=remove_support hd hz₃ (by omega)
    rw[z_mixed] at hd'
    refine ih ?_ ?_ hd'
    · simp[tailSize];omega
    · simp[headSize] at hm ⊢
      rw[show m+(a+1)=m+1+a by omega];exact hm
  · have hd':=remove_support hd (by omega:0<d 4) (by omega)
    rw[v_mixed] at hd'
    refine ih ?_ ?_ hd'
    · simp[tailSize];omega
    · simp[headSize] at hm ⊢
      rw[show m+a+(b+1)=m+1+a+b by omega];exact hm
def loadWeights(G C:ℕ):Fin 5→ℕ:= ![G,G,G,C,C]
theorem weight_formula(G C:ℕ)(d:Fin 5 →₀ ℕ):
  Finsupp.weight (loadWeights G C) d=G*headSize d+C*tailSize d:=by
 simp[Finsupp.weight_eq_sum,Fin.sum_univ_five,loadWeights,headSize,tailSize]
 ring
theorem Supply.level_order(s:Supply g w t h U)(hi:i<horizon h)(hp:P∈layer U h i)
  (hz:z∈t):
  WOrd (loadWeights (45478+h) (3*h)) (physicalPoint g w z) (entry P) (i+1):=by
 intro d hd
 rw[weight_formula]
 by_contra! hc
 exact s.tag_support (a:=0) (b:=0) hi hp hz rfl (by simpa using Nat.le_of_lt_succ hc) hd
end Atlas71.Physical
end
end

/- AtlasFiltration71 -/
section
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable{σ ι K L:Type} [Field K][Field L]
local notation "R" => MvPolynomial σ K
variable{w:σ→ℕ}{d:σ →₀ ℕ}{f g:MvPolynomial σ K}{s t:ℕ}
variable{I J:Ideal (MvPolynomial σ K)}
variable(e:(Fin 3 ⊕ ι) ≃ σ)(A:ι→ℕ)(Γ:Set (σ→K))
def sections(w:σ→ℕ)(t:ℕ):Submodule K R where
 carrier:={f | f∈boxSpace e K 88021 28892 A∧ ∀x∈Γ,WOrd w x f t}
 zero_mem':=⟨Submodule.zero_mem _,fun _ _=>WOrd.zero _ _ _⟩
 add_mem' hf hg:=⟨Submodule.add_mem _ hf.1 hg.1,fun x hx=>(hf.2 x hx).add (hg.2 x hx)⟩
 smul_mem' c _ hf:=⟨Submodule.smul_mem _ c hf.1,fun x hx=>(hf.2 x hx).smul c⟩
theorem sections_le(w:σ→ℕ)(t:ℕ):
  sections e A Γ w t≤boxSpace e K 88021 28892 A:=fun _ hf=>hf.1
instance finite_sections [Fintype σ] [Fintype ι] (w:σ→ℕ) (t:ℕ):
  Module.Finite K (sections e A Γ w t):=by
 have:=(box_good e K 88021 28892 A).2
 exact Submodule.finiteDimensional_of_le (sections_le e A Γ w t)
def filtration(T:ℕ)(hw:∀i,0<w i):Net K σ where
 w:=w
 T:=T
 V:=sections e A Γ w
 initial:=⟨box_one e,fun _ _ _ _=>Nat.zero_le _⟩
 nested:=fun _ _ h _ hf=>⟨hf.1,fun x hx=>(hf.2 x hx).lower h⟩
 derive:=fun _ _ hf i=>⟨box_partial e hf.1 i,fun x hx=>(hf.2 x hx).partial i⟩
 bound:=hw
theorem sample_top{x:σ→K}(hx:x∈Γ)(T:ℕ)(hw:∀i,0<w i):
  (filtration e A Γ T hw).top (RingHom.ker ((aeval x:MvPolynomial σ K →ₐ[K] K)))=0:=by
 let N:=filtration e A Γ T hw
 let I:=RingHom.ker ((aeval x:MvPolynomial σ K →ₐ[K] K))
 have hh:I≠ ⊤ := by
  intro h
  have h₁:aeval x (1:R)=0:=(Ideal.eq_top_iff_one I).mp h
  simp at h₁
 obtain⟨f,hf,hn⟩:=N.attain hh
 exact Nat.eq_zero_of_not_pos fun ht=>hn ((hf.2 x hx).vanish ht)
theorem sections_rank[Fintype σ][Fintype ι][Algebra L K](ord:MonomialOrder σ)
  (n:ℕ)(p:Fin n→MvPolynomial σ L)
  (li:LinearIndependent L p)(hb:∀j,p j∈boxSpace e L 88021 28892 A)
  (ho:∀j x,x∈Γ→ ∃y:σ→ L,algebraMap L K ∘ y=x∧WOrd w y (p j) t):
  n≤Module.finrank K (sections e A Γ w t):=by
 let V:=Submodule.span L (Set.range p)
 have hn:n=Module.finrank L V:=by
  simpa[V] using (finrank_span_eq_card li).symm
 rw[hn]
 have:Module.Finite L V:=Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))
 apply larger_rank K ord
 have h:V≤((sections e A Γ w t).restrictScalars L).comap
   (MvPolynomial.mapAlgHom (Algebra.ofId L K)).toLinearMap:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  change MvPolynomial.map (algebraMap L K) (p j)∈sections e A Γ w t
  refine⟨(mem_restrictSupport_iff _).mpr
   (Set.Subset.trans (support_map_subset _ _) ((mem_restrictSupport_iff _).mp (hb j))),?_⟩
  intro x hx
  obtain⟨y,rfl,hy⟩:=ho j x hx
  exact hy.map _
 exact fun f hf=>h hf
end Atlas71.Multi
end
end
end
end
namespace Atlas71.Lift
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 15000
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open K1 (I K p)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift nodeL seedPair MarkResidues residueAt)
open Koala6971.Order2 (Source2 RawSource2 hasse2 hasse2_add hasse2_mul hasse2_C hasse2_map evalSeedAt)
open Koala7000.Plucker Koala7054.Contact
open scoped Classical

open K1_13 (OrderAt)
open Atlas71.Physical (row_partial step_vanish orderAt_vanishes)
variable{F H K₀ M U T:Polynomial L}{G:Polynomial SeedField}{n j:ℕ}
variable{P:Source2}{i:Fin 2}{a:SeedPoly}{z:K}
variable{h:ℕ}{D:PoleData h}{Crt:CRTLift D}{f:Polynomial K}

abbrev mobileTangent(A:Polynomial SeedPoly):RingDeriv Source2:=
 JetD A A.derivative (hasse2 A)
def mobileAdjust(i:Fin 2)(a:SeedPoly)(A:Polynomial SeedPoly):RingDeriv Source2:=
 plusD (mobileTangent A) (linD (seed a) (src i))
abbrev mobileMap(A:Polynomial SeedPoly):=A.map (algebraMap SeedPoly SeedField)
lemma mobileAdjust_transfer(i:Fin 2)(a:SeedPoly)(H:Polynomial L)(U:Polynomial SeedPoly)(T:Polynomial L)(G:Polynomial SeedField)
  (x y z:Polynomial SeedField)
  (he:block H*x=block T*(mobileMap U-scalar a*dS i G))
  (hf:block H*y+(block H).derivative*x =
   block T*(mobileMap U.derivative-scalar a*(dS i G).derivative))
  (hg:block H*z+(block H).derivative*y+hasse2 (block H)*x =
   block T*(mobileMap (hasse2 U)-scalar a*hasse2 (dS i G))):
  ∃E:RingDeriv RawSource2,
   (∀K:Polynomial L,E (MvPolynomial.C (block K))=0) ∧
   ∀P,MvPolynomial.C (block T)*shift H G (mobileAdjust i a U P)=E (shift H G P):=by
 let E:=plusD (JetD x y z) (linD (MvPolynomial.C (block T)*MvPolynomial.C (scalar a)) (outD i))
 refine⟨E,fun K=>by simp[E,plusD_eq,linD_eq,jetD_C,outD_block],?_⟩
 refine transfer (shift H G) (mobileAdjust i a U) E (MvPolynomial.C (block T)) ?_ ?_
 · intro c
   have hs:shift H G (src i (MvPolynomial.C c))= outD i (shift H G (MvPolynomial.C c)):=by
    rw[src,varyD_C,shift_C,shift_C,outD,varyD_C,
     varyD_map (seedD i) _ (liftDerivFrac_alg (seedD i))]
   rw[mobileAdjust,plusD_eq,linD_eq,mobileTangent,jetD_C,zero_add,map_mul,hs,shift_seed,shift_C]
   simp[E,plusD_eq,linD_eq,jetD_C,mul_assoc]
 · intro j
   have hi:src i (MvPolynomial.X j)=0:=varyD_X _ _
   unfold E
   rw[mobileAdjust,plusD_eq,linD_eq,hi,mul_zero,add_zero,mobileTangent,jetD_X,
    plusD_eq,linD_eq,outD_tri,shift_X,jetD_tri]
   have hz {A:Type} (x y z:A): ![x,y,z] ⟨0,by decide⟩=x:=rfl
   have ho {A:Type} (x y z:A): ![x,y,z] ⟨1,by decide⟩=y:=rfl
   have ht {A:Type} (x y z:A): ![x,y,z] ⟨2,by decide⟩=z:=rfl
   fin_cases j<;>simp only[hz,ho,ht] <;>
    rw[shift_C]<;>first | rw[he] | rw[hf] | rw[hg]
   all_goals simp only[map_mul,map_sub];ring
lemma protectedAt.mobileMove{U:Polynomial SeedPoly}(h:protectedAt H G n T P)
  (hH:H=M*K₀)(ha:block M∣mobileMap U-scalar a*dS i G)(j:ℕ):
  protectedAt H G n (T*(K₀^3)^j) ((mobileAdjust i a U)^[j] P):=by
 obtain⟨N,hN⟩:=ha
 have hN₁:mobileMap U.derivative-scalar a*(dS i G).derivative =
   block M*N.derivative+(block M).derivative*N:=by
  have he:=congrArg Polynomial.derivative hN
  rw[map_sub,Polynomial.derivative_mul,scalar,Polynomial.derivative_C,
   zero_mul,zero_add,Polynomial.derivative_mul,mobileMap,Polynomial.derivative_map] at he
  exact he.trans (add_comm _ _)
 have hN₂:mobileMap (hasse2 U)-scalar a*hasse2 (dS i G) =
   block M*hasse2 N+(block M).derivative*N.derivative+hasse2 (block M)*N:=by
  have he:=congrArg hasse2 hN
  rw[show ∀x y:Polynomial SeedField,hasse2 (x-y)=hasse2 x-hasse2 y
   from fun x y=>map_sub (Polynomial.hasseDeriv 2) x y,hasse2_mul,scalar,
   Polynomial.derivative_C,hasse2_C,zero_mul,add_zero,zero_mul,add_zero,hasse2_mul,
   mobileMap,hasse2_map] at he
  exact he
 let k:=block K₀
 let x:=k^2*N
 let y:=k^2*N.derivative-k*k.derivative*N
 let z:=k^2*hasse2 N-k*k.derivative*N.derivative+(k.derivative^2-k*hasse2 k)*N
 have hd:block H=block M*k:=by rw[hH];exact Polynomial.map_mul _
 have ht:block (K₀^3)=k^3:=Polynomial.map_pow _ _
 have hh:block H*x=block (K₀^3)*(mobileMap U-scalar a*dS i G):=by
  rw[hd,ht,hN]
  unfold x
  ring
 have hh₁:block H*y+(block H).derivative*x =
   block (K₀^3)*(mobileMap U.derivative-scalar a*(dS i G).derivative):=by
  rw[hd,ht,hN₁,Polynomial.derivative_mul]
  unfold x y
  ring
 have hh₂:block H*z+(block H).derivative*y+hasse2 (block H)*x =
   block (K₀^3)*(mobileMap (hasse2 U)-scalar a*hasse2 (dS i G)):=by
  rw[hd,ht,hN₂,Polynomial.derivative_mul,hasse2_mul]
  unfold x y z
  ring
 obtain⟨_,he,hf⟩:=mobileAdjust_transfer i a H U (K₀^3) G x y z hh hh₁ hh₂
 exact h.iter he hf j

def StrongLower(z:K)(F:Polynomial L)(i:Fin 2)(j:ℕ)(Q:Source2):=
 ∀u v:ℕ,u<j→u+v≤j→OrderAt (specialize ((src i)^[v] Q) z) F (u+1)

lemma src_partial(i:Fin 2)(t:Fin 3):
  Function.Commute (src i) (MvPolynomial.pderiv t:Source2→ Source2):=by
 intro Q
 induction Q using MvPolynomial.induction_on with
 | C c=>rw[MvPolynomial.pderiv_C,RingDeriv.map_zero,src,varyD_C,MvPolynomial.pderiv_C]
 | add A B ha hb=>simp only[RingDeriv.map_add,map_add,ha,hb]
 | mul_X A j ha=>
  have hv:src i (MvPolynomial.X j)=0:=varyD_X _ _
  have hv':src i (MvPolynomial.pderiv t (MvPolynomial.X j))=0:=by
   by_cases hj:j=t
   · subst j;simp
   simp[MvPolynomial.pderiv_X_of_ne hj]
  simp only[MvPolynomial.pderiv_mul,RingDeriv.leibniz,RingDeriv.map_add,map_add,hv,hv',
   map_zero,mul_zero,zero_mul,zero_add,add_zero,ha]
  ring

lemma StrongLower.partial(h:StrongLower z F i (j+1) P)(t:Fin 3):
  StrongLower z F i j (MvPolynomial.pderiv t P):=by
 intro u v hu hv
 rw[(src_partial i t).iterate_left v P,row_partial]
 exact step_vanish _ (h (u+1) v (by omega) (by omega))

lemma StrongLower.fixed(h:StrongLower z F i (j+1) P):StrongLower z F i j P:=
 fun u v hu hv=>h u v (by omega) (by omega)

lemma StrongLower.more(h:StrongLower z F i (j+1) P):StrongLower z F i j (src i P):=by
 intro u v hu hv
 rw[←Function.iterate_succ_apply]
 exact h u (v+1) (by omega) (by omega)

lemma tangent_iter_left(U:Polynomial L)(j:ℕ)(B:Polynomial SeedPoly)(P:Source2):
  (tangent U)^[j] (MvPolynomial.C B*P)=MvPolynomial.C B*(tangent U)^[j] P:=by
 induction j with
 | zero=>rfl
 | succ j ih=>
  have h:tangent U (MvPolynomial.C B)=0:=jetD_C _ _ _ _
  rw[Function.iterate_succ_apply',ih,RingDeriv.leibniz,h,mul_zero,add_zero,
   Function.iterate_succ_apply']

lemma tangent_expand(U:Polynomial L)(P:Source2):
  tangent U P=MvPolynomial.C (ambient U)*MvPolynomial.pderiv 0 P +
   (MvPolynomial.C (ambient U.derivative)*MvPolynomial.pderiv 1 P +
    MvPolynomial.C (ambient (hasse2 U))*MvPolynomial.pderiv 2 P):=by
 simp only[tangent,JetD,plusD_eq,linD_eq,partialD_val]

lemma strong_vanish(U:Polynomial L)
  (h:OrderAt (specialize P z) F (j+1)):
  atL ((tangent U)^[j] P) z F=0:=by
 induction j generalizing P with
 | zero=>
  rw[Function.iterate_zero_apply,←atJet_eq]
  exact orderAt_vanishes (by decide) h
 | succ j ih=>
  have hh (r:Fin 3):atL ((tangent U)^[j] (MvPolynomial.pderiv r P)) z F=0:=by
   apply ih
   rw[row_partial]
   exact step_vanish _ h
  rw[Function.iterate_succ_apply,tangent_expand]
  simp only[iter_add,tangent_iter_left,atL,map_add,map_mul]
  unfold atL at hh
  simp only[hh,mul_zero,add_zero]

lemma mobile_product(i:Fin 2)(a:SeedPoly)(A B:Polynomial SeedPoly)(P:Source2):
  mobileAdjust i a A (MvPolynomial.C B*P) =
   MvPolynomial.C (B*A)*MvPolynomial.pderiv 0 P +
   (MvPolynomial.C (B*A.derivative)*MvPolynomial.pderiv 1 P +
    MvPolynomial.C (B*hasse2 A)*MvPolynomial.pderiv 2 P) +
   MvPolynomial.C (Polynomial.C a*polyCoeffDeriv (seedD i) B)*P +
   MvPolynomial.C (Polynomial.C a*B)*src i P:=by
 have ht:mobileTangent A (MvPolynomial.C B)=0:=jetD_C _ _ _ _
 have hs:src i (MvPolynomial.C B)=MvPolynomial.C (polyCoeffDeriv (seedD i) B):=
  varyD_C _ _
 rw[mobileAdjust,plusD_eq,linD_eq,RingDeriv.leibniz,ht,RingDeriv.leibniz,hs]
 simp only[mobileTangent,JetD,seed,plusD_eq,linD_eq,partialD_val,map_mul]
 ring

lemma mobile_value{A:Polynomial SeedPoly}(hA:A.map (evalSeedAt z)=U)
  (hl:StrongLower z F i j P)(a:SeedPoly)(B:Polynomial SeedPoly):
  atL ((mobileAdjust i a A)^[j] (MvPolynomial.C B*P)) z F =
   B.map (evalSeedAt z)*atL ((tangent U)^[j] P) z F:=by
 have hval (C:Polynomial SeedPoly):atL (MvPolynomial.C C) z F =
   C.map (evalSeedAt z):=by
  rw[atL,MvPolynomial.eval₂Hom_C]
  rfl
 have hconst (Q:Polynomial L):atL (MvPolynomial.C (ambient Q)) z F=Q:=by
  rw[hval,ambient,Polynomial.map_map]
  have he:(evalSeedAt z).comp (algebraMap L SeedPoly)=RingHom.id L:=by
   ext x
   simp[evalSeedAt,MvPolynomial.algebraMap_eq]
  rw[he,Polynomial.map_id]
 have hsum (P Q:Source2):atL (P+Q) z F=atL P z F+atL Q z F:=map_add _ _ _
 have hprod (P Q:Source2):atL (P*Q) z F=atL P z F*atL Q z F:=map_mul _ _ _
 induction j generalizing P B with
 | zero=>rw[Function.iterate_zero_apply,Function.iterate_zero_apply,hprod,hval]
 | succ j ih=>
  have hp:=strong_vanish U (hl j 0 (by omega) (by omega))
  have hq:=strong_vanish U (hl j 1 (by omega) (by omega))
  rw[Function.iterate_zero_apply] at hp
  rw[Function.iterate_one] at hq
  rw[Function.iterate_succ_apply,mobile_product,Function.iterate_succ_apply (tangent U),
   tangent_expand]
  simp only[iter_add,tangent_iter_left,hsum]
  rw[ih (hl.partial 0),ih (hl.partial 1),ih (hl.partial 2),ih hl.fixed,ih hl.more,hp,hq]
  simp only[hprod,hconst]
  simp only[Polynomial.map_mul,hA,←Polynomial.derivative_map,←hasse2_map]
  ring

lemma mobile_eq{A:Polynomial SeedPoly}(hA:A.map (evalSeedAt z)=U)
  (hl:StrongLower z F i j P)(a:SeedPoly):
  atL ((mobileAdjust i a A)^[j] P) z F=atL ((tangent U)^[j] P) z F:=by
 simpa using mobile_value hA hl a 1

abbrev plug(z:K):=Polynomial.mapRingHom (evalSeedAt z)
abbrev promote:=Polynomial.mapRingHom (algebraMap SeedPoly SeedField)

lemma plug_ambient(z:K)(U:Polynomial L):plug z (ambient U)=U:=by
 change (ambient U).map (evalSeedAt z)=U
 rw[ambient,Polynomial.map_map]
 have he:(evalSeedAt z).comp (algebraMap L SeedPoly)=RingHom.id L:=by
  ext x
  simp[evalSeedAt,MvPolynomial.algebraMap_eq]
 rw[he,Polynomial.map_id]

lemma promote_ambient(U:Polynomial L):promote (ambient U)=block U:=by
 change (ambient U).map (algebraMap SeedPoly SeedField)=block U
 rw[ambient,Polynomial.map_map]
 have he:(algebraMap SeedPoly SeedField).comp (algebraMap L SeedPoly)=algebraMap L SeedField:=
  RingHom.ext fun a=>(IsScalarTower.algebraMap_apply L SeedPoly SeedField a).symm
 rw[he]

lemma primitive_inverse(B:Polynomial SeedPoly)(β:L)(e:ℕ)
  (hβ:(plug z B).eval β≠0):
  ∃c:SeedPoly, ∃Kinv:Polynomial SeedPoly,evalSeedAt z c=1 ∧
   ambient (pt β^e)∣B*Kinv-Polynomial.C c:=by
 let b:=B.eval (algebraMap L SeedPoly β)
 let u:=(evalSeedAt z b)^e
 have he:evalSeedAt z b=(plug z B).eval β:=by
  unfold b
  rw[←Polynomial.eval_map_apply]
  have hB:evalSeedAt z (algebraMap L SeedPoly β)=β:=by
   simp[evalSeedAt,MvPolynomial.algebraMap_eq]
  rw[hB]
  rfl
 have hu:u≠0:=pow_ne_zero _ (by rwa[he])
 obtain⟨Kinv,hY⟩:=sub_dvd_pow_sub_pow (Polynomial.C b) (Polynomial.C b-B) e
 rw[sub_sub_cancel] at hY
 have hb:ambient (pt β)∣Polynomial.C b-B:=by
  rw[ambient,pt,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,
   Polynomial.dvd_iff_isRoot,Polynomial.IsRoot.def,Polynomial.eval_sub,Polynomial.eval_C]
  exact sub_self _
 let l:=algebraMap L SeedPoly u⁻¹
 refine⟨l*b^e,Polynomial.C l*Kinv,?_,?_⟩
 · have hl:evalSeedAt z l=u⁻¹:=by simp[l,evalSeedAt,MvPolynomial.algebraMap_eq]
   rw[map_mul,map_pow,hl]
   exact inv_mul_cancel₀ hu
 have hm:ambient (pt β^e)∣(Polynomial.C b-B)^e:=by
  rw[ambient,Polynomial.map_pow]
  exact pow_dvd_pow_of_dvd hb _
 convert hm.mul_left (-Polynomial.C l) using 1
 rw[map_mul,map_pow]
 linear_combination -(Polynomial.C l)*hY

lemma mobile_lift{β:L}{e:ℕ}(a₀:L)(B:Polynomial SeedPoly)
  (A:Polynomial L)(R:Polynomial SeedField)
  (hβ:(plug z B).eval β≠0)
  (ha:pt β^e∣(plug z B)^2*U+Polynomial.C a₀*A)
  (hr:block (pt β^e)∣(promote B)^2*R+block A):
  ∃W:Polynomial SeedPoly, ∃a:SeedPoly,plug z W=U ∧
   block (pt β^e)∣promote W-scalar a*R:=by
 obtain⟨c,Kinv,hc,hY⟩:=primitive_inverse B β e hβ
 let M:=pt β^e
 let a₁:=algebraMap L SeedPoly a₀
 let W:= -(Polynomial.C a₁*Kinv^2*ambient A)
 let a:=a₁*c^2
 have hh:ambient M∣(B*Kinv)^2-(Polynomial.C c)^2:=
  hY.trans (sub_dvd_pow_sub_pow _ _ _)
 have hp:M∣(plug z B*plug z Kinv)^2-1:=by
  have h:=map_dvd (plug z) hh
  rw[plug_ambient,map_sub,map_pow,map_pow,map_mul] at h
  have ht:plug z (Polynomial.C c)=1:=by
   change (Polynomial.C c).map (evalSeedAt z)=1
   rw[Polynomial.map_C,hc,map_one]
  rwa[ht,one_pow] at h
 have hc':plug z (Polynomial.C a₁)=Polynomial.C a₀:=by
  change (Polynomial.C a₁).map (evalSeedAt z)=_
  simp[a₁,Polynomial.map_C,evalSeedAt,MvPolynomial.algebraMap_eq]
 have hu:M∣U-plug z W:=by
  convert dvd_sub (ha.mul_left ((plug z Kinv)^2)) (hp.mul_left U) using 1
  unfold W
  rw[map_neg,map_mul,map_mul,map_pow,hc',plug_ambient]
  ring
 have hv:block M∣promote (ambient (U-plug z W)):=by
  rw[promote_ambient]
  exact map_dvd (Polynomial.mapRingHom (algebraMap L SeedField)) hu
 refine⟨W+ambient (U-plug z W),a,?_,?_⟩
 · rw[map_add,plug_ambient];ring
 have hh':=map_dvd promote hh
 rw[promote_ambient,map_sub,map_pow,map_pow,map_mul] at hh'
 have hh₂:promote (Polynomial.C a₁)*(promote (Polynomial.C c))^2=scalar a:=by
  change (Polynomial.C a₁).map _*((Polynomial.C c).map _)^2=_
  rw[Polynomial.map_C,Polynomial.map_C]
  simp only[a,scalar,map_mul,map_pow]
 rw[map_add,add_sub_right_comm]
 apply dvd_add _ hv
 convert dvd_sub (hh'.mul_left (promote (Polynomial.C a₁)*R))
  (hr.mul_left (promote (Polynomial.C a₁)*(promote Kinv)^2)) using 1
 unfold W
 rw[map_neg,map_mul,map_mul,map_pow,promote_ambient,←hh₂]
 ring

lemma protectedAt.atMovingRoot
  (hp:protectedAt (D.block i) (singleLift i Crt) n T P)
  (hr:MarkResidues D z f)(hl:StrongLower z (liftPoly f) i j P)
  {β a:L}{e:ℕ}{N:Polynomial L}
  (he:D.block i=(pt β)^e*N)(hc:IsCoprime ((pt β)^e) N)
  (hepos:0<e)
  (ha:(pt β)^e∣(residueAt D i (seedPair z i))^2*U +
   Polynomial.C a*(D.offset i*D.constant i)):
  ((pt β)^e)^n∣T*atL ((tangent U)^[j] P) z (liftPoly f):=by
 let B:=ambient (D.constant i)+Polynomial.C (MvPolynomial.X i)*ambient (D.slope i)
 have hB:plug z B=residueAt D i (seedPair z i):=by
  have hX:plug z (Polynomial.C (MvPolynomial.X i))=Polynomial.C (seedPair z i):=by
   change (Polynomial.C (MvPolynomial.X i)).map (evalSeedAt z)=_
   simp[Polynomial.map_C,evalSeedAt]
  unfold B
  rw[map_add,map_mul,plug_ambient,plug_ambient,hX]
  rfl
 have hβ:(plug z B).eval β≠0:=by
  rw[hB]
  have hzero:(D.block i).eval β=0:=by
   rw[he,Polynomial.eval_mul,Polynomial.eval_pow,pt,Polynomial.eval_sub,
    Polynomial.eval_X,Polynomial.eval_C,sub_self,zero_pow (ne_of_gt hepos),zero_mul]
  intro hb
  obtain⟨q,r,hqr⟩:=(hr i).1
  have h:=congrArg (Polynomial.eval β) hqr
  simp only[Polynomial.eval_add,Polynomial.eval_mul,hb,hzero,mul_zero,zero_add,
   Polynomial.eval_one] at h
  exact zero_ne_one h
 have hG:block (pt β^e)∣(promote B)^2*dS i (singleLift i Crt) +
   block (D.offset i*D.constant i):=by
  have hb:promote B=block (D.constant i)+vSeed i*block (D.slope i):=by
   unfold B
   rw[map_add,map_mul,promote_ambient,promote_ambient]
   congr 2
   change (Polynomial.C (MvPolynomial.X i)).map (algebraMap SeedPoly SeedField)=_
   rw[Polynomial.map_C]
  rw[hb,show block (D.offset i*D.constant i) =
   block (D.offset i)*block (D.constant i) from Polynomial.map_mul _]
  apply dvd_trans _ (seed_diff i Crt hr)
  rw[he]
  exact map_dvd (Polynomial.mapRingHom (algebraMap L SeedField)) (dvd_mul_right _ _)
 rw[←hB] at ha
 obtain⟨W,b,hW,hb⟩:=mobile_lift a B _ _ hβ ha hG
 have hv:=(hp.mobileMove he hb j).atValue hr
 have hv':=mobile_eq (U:=U) (A:=W) hW hl b
 rw[hv',he,mul_pow,mul_right_comm T] at hv
 exact(hc.pow_right.pow).dvd_of_dvd_mul_right ((dvd_mul_right _ _).trans hv)

end
end Atlas71.Lift
noncomputable section
namespace Atlas71.Lift.Wronskian
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
open Polynomial Module Finset
open scoped Classical Polynomial
variable{L:Type} [Field L]{d:ℕ}
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
/-- Remove a highest nonzero coefficient, losing at most one dimension. -/
theorem peel(V:Submodule L L[X])[Module.Finite L V](hv:0<finrank L V)
  (hd:∀f∈V,f.natDegree≤d):
  ∃f∈V,f≠0∧ ∃W:Submodule L L[X],W≤V∧finrank L V≤finrank L W+1 ∧
   ∀g∈W,g≠0→ g.natDegree<f.natDegree:=by
 letI:Nontrivial V:=finrank_pos_iff.mp hv
 obtain⟨v,hv'⟩:=exists_ne (0:V)
 let P (n:ℕ):= ∃f∈V,f≠0∧f.natDegree=n
 have hP:P v.val.natDegree:=⟨v,v.property,fun h=>hv' (Subtype.ext h),rfl⟩
 obtain⟨f,hf,hn,hmax⟩:=Nat.findGreatest_spec (P:=P) (hd v v.property) hP
 let z:=(lcoeff L f.natDegree).comp V.subtype
 refine⟨f,hf,hn,z.ker.map V.subtype,?_,?_,?_⟩
 · rintro _ ⟨g,_,rfl⟩
   exact g.property
 · rw[Submodule.finrank_map_subtype_eq]
   have hl:=z.range.finrank_le
   rw[Module.finrank_self] at hl
   have:=z.finrank_range_add_finrank_ker
   omega
 rintro _ ⟨g,hg,rfl⟩ hne
 change (g:L[X])≠0 at hne
 have hu:(g:L[X]).natDegree≤f.natDegree:=by
  rw[hmax]
  exact Nat.le_findGreatest (P:=P) (hd g g.property) ⟨g,g.property,hne,rfl⟩
 refine lt_of_le_of_ne hu ?_
 intro he
 have hz:(g:L[X]).coeff f.natDegree=0:=hg
 rw[←he] at hz
 exact leadingCoeff_ne_zero.mpr hne hz

theorem three(V:Submodule L L[X])[Module.Finite L V](hr:3≤finrank L V)
  (hd:∀f∈V,f.natDegree≤d):
  ∃f:Fin 3→ L[X],(∀i,f i∈V)∧(∀i,f i≠0) ∧
   (f 0).natDegree<(f 1).natDegree∧(f 1).natDegree<(f 2).natDegree:=by
 obtain⟨h,hh,nh,W,hw,hW,hh'⟩:=peel V (by omega) hd
 letI:=Submodule.finiteDimensional_of_le hw
 obtain⟨g,hg,ng,U,hu,hU,hg'⟩:=peel W (by omega) (fun p hp=>hd p (hw hp))
 letI:=Submodule.finiteDimensional_of_le hu
 obtain⟨f,hf,nf,_⟩:=peel U (by omega) (fun p hp=>hd p (hw (hu hp)))
 refine⟨![f,g,h],?_,?_,hg' f hf nf,hh' g hg ng⟩
 · intro i
   fin_cases i
   · exact hw (hu hf)
   · exact hw hg
   · exact hh
 · intro i
   fin_cases i
   · exact nf
   · exact ng
   · exact nh

def entry(f:L[X])(i:ℕ):=Polynomial.X^i*hasseDeriv i f

theorem entry_coeff(f:L[X])(i n:ℕ):
  (entry f i).coeff n=(n.choose i:L)*f.coeff n:=by
 rw[entry,coeff_X_pow_mul']
 split
 · rename_i h
   rw[hasseDeriv_coeff,Nat.sub_add_cancel h]
 · rename_i h
   simp[Nat.choose_eq_zero_of_lt (not_le.mp h)]

theorem entry_le(f:L[X])(i:ℕ):(entry f i).natDegree≤f.natDegree:=by
 apply natDegree_le_iff_coeff_eq_zero.mpr
 intro j hj
 rw[entry_coeff,coeff_eq_zero_of_natDegree_lt hj,mul_zero]

theorem binom_two(n:ℕ):(2:L)*(n.choose 2:L)=n*((n:L)-1):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[Nat.choose_succ_succ,Nat.choose_one_right]
  push_cast
  linear_combination ih

def table(f:Fin 3→ L[X]):Matrix (Fin 3) (Fin 3) L[X]:=
 Matrix.of fun i j=>entry (f i) j.val

theorem table_coeff(f:Fin 3→ L[X]):
  let a:=(f 0).natDegree
  let b:=(f 1).natDegree
  let c:=(f 2).natDegree
  (2:L)*(table f).det.coeff (a+b+c) =
   ((b:L)-a)*((c:L)-a)*((c:L)-b) *
    (f 0).leadingCoeff*(f 1).leadingCoeff*(f 2).leadingCoeff:=by
 intro a b c
 have h (i j k:ℕ):
   (entry (f 0) i*entry (f 1) j*entry (f 2) k).coeff (a+b+c) =
    ((a.choose i:L)*(f 0).leadingCoeff) *
    ((b.choose j:L)*(f 1).leadingCoeff) *
    ((c.choose k:L)*(f 2).leadingCoeff):=by
  rw[coeff_mul_add_eq_of_natDegree_le
   (natDegree_mul_le.trans (Nat.add_le_add (entry_le (f 0) i) (entry_le (f 1) j)))
   (entry_le (f 2) k),
   coeff_mul_add_eq_of_natDegree_le (entry_le (f 0) i) (entry_le (f 1) j)]
  simp only[entry_coeff,coeff_natDegree]
  rfl
 simp only[Matrix.det_fin_three,table,Matrix.of_apply,coeff_sub,coeff_add,h]
 change (2:L)*_=_
 norm_num[Nat.choose_one_right]
 let l:=(f 0).leadingCoeff*(f 1).leadingCoeff*(f 2).leadingCoeff
 have ha:=binom_two (L:=L) a
 have hb:=binom_two (L:=L) b
 have hc:=binom_two (L:=L) c
 linear_combination
  ((c:L)-b)*((f 0).leadingCoeff*(f 1).leadingCoeff*(f 2).leadingCoeff)*ha +
  ((a:L)-c)*((f 0).leadingCoeff*(f 1).leadingCoeff*(f 2).leadingCoeff)*hb +
  ((b:L)-a)*((f 0).leadingCoeff*(f 1).leadingCoeff*(f 2).leadingCoeff)*hc

theorem table_nonzero{f:Fin 3→ L[X]}
  (hd:∀i,(f i).natDegree≤d)(hn:∀i,f i≠0)
  (hab:(f 0).natDegree<(f 1).natDegree)(hbc:(f 1).natDegree<(f 2).natDegree)
  (hchar:∀i≤d, ∀j≤d,(i:L)=j→i=j):(table f).det≠0:=by
 have hs (i j:Fin 3) (h:(f i).natDegree<(f j).natDegree):
   ((f j).natDegree:L)-(f i).natDegree≠0:=
  sub_ne_zero.mpr (fun e=>h.ne (hchar _ (hd i) _ (hd j) e.symm))
 have hl (i:Fin 3):=leadingCoeff_ne_zero.mpr (hn i)
 have hh:=mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
  (hs 0 1 hab) (hs 0 2 (lt_trans hab hbc))) (hs 1 2 hbc)) (hl 0)) (hl 1)) (hl 2)
 intro hz
 have he:=table_coeff f
 dsimp only at he
 rw[hz,coeff_zero,mul_zero] at he
 exact hh he.symm

theorem directions(V:Submodule L L[X])[Module.Finite L V](hr:3≤finrank L V)
  (hd:∀f∈V,f.natDegree≤d)(hchar:∀i≤d, ∀j≤d,(i:L)=j→i=j):
  ∃T:L[X],T≠0∧ ∀x,T.eval x≠0→ ∀v:Fin 3→ L,
   ∃f∈V, ∀i:Fin 3,(hasseDeriv i.val f).eval x=v i:=by
 obtain⟨f,hf,hn,hab,hbc⟩:=three V hr hd
 have hh:=table_nonzero (fun i=>hd (f i) (hf i)) hn hab hbc hchar
 refine⟨Polynomial.X*(table f).det,mul_ne_zero X_ne_zero hh,?_⟩
 intro x hx v
 rw[eval_mul,eval_X] at hx
 have hx':=left_ne_zero_of_mul hx
 have he:=right_ne_zero_of_mul hx
 let B:=((evalRingHom x).mapMatrix (table f)).transpose
 have hunit:IsUnit B:=by
  rw[Matrix.isUnit_iff_isUnit_det]
  unfold B
  rw[Matrix.det_transpose,←RingHom.map_det]
  exact isUnit_iff_ne_zero.mpr he
 obtain⟨c,hc⟩:=Matrix.mulVec_surjective_iff_isUnit.mpr hunit
  (fun i:Fin 3=>x^i.val*v i)
 refine⟨∑j,c j•f j,V.sum_mem (fun j _=>V.smul_mem _ (hf j)),?_⟩
 intro i
 have h:=congrFun hc i
 apply mul_left_cancel₀ (pow_ne_zero i.val hx')
 rw[←h]
 simp only[map_sum,map_smul,eval_finsetSum,eval_smul,smul_eq_mul,
  Finset.mul_sum,Matrix.mulVec,dotProduct]
 apply Finset.sum_congr rfl
 intro j _
 change x^i.val*(c j*(hasseDeriv i.val (f j)).eval x) =
  (entry (f j) i.val).eval x*c j
 rw[entry,eval_mul,eval_pow,eval_X]
 ring

end Atlas71.Lift.Wronskian
end
namespace P0_9_4
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
noncomputable section
open Polynomial K1_13 Module
open scoped Classical
private theorem wr_coeff_line(P:MvPolynomial (Fin 3) Geom)(v:Fin 3→Geom)(j:ℕ):
  (MvPolynomial.eval₂ Polynomial.C (fun i=>Polynomial.C (v i)*Polynomial.X) P).coeff j =
   MvPolynomial.eval v (MvPolynomial.homogeneousComponent j P):=by
 classical
 rw[MvPolynomial.eval₂_eq,Polynomial.finsetSum_coeff,MvPolynomial.homogeneousComponent_apply]
 change _=MvPolynomial.eval₂Hom (RingHom.id _) v _
 rw[map_sum,Finset.sum_filter]
 apply Finset.sum_congr rfl
 intro m _
 rw[MvPolynomial.eval₂Hom_monomial]
 simp only[Finsupp.prod,mul_pow,Finset.prod_mul_distrib, ←map_pow (Polynomial.C (R:=Geom)),
  ←map_prod (Polynomial.C (R:=Geom)), ←map_mul (Polynomial.C (R:=Geom)), ←mul_assoc,Finset.prod_pow_eq_pow_sum,
  Polynomial.coeff_C_mul_X_pow,RingHom.id_apply,Finsupp.degree_apply]
 split_ifs<;>simp_all
private theorem wr_line_at(P:Row 3)(S U:(Polynomial Geom))(x:Geom):
  (line P S U).map (evalRingHom x) =
   MvPolynomial.eval₂ Polynomial.C (fun i:Fin 3=>Polynomial.C ((jet U i).eval x) *
    Polynomial.X) (MvPolynomial.map (evalRingHom x) (shiftJet P S)):=by
 let f:=evalRingHom x
 let g (i:Fin 3):(Polynomial Geom):=Polynomial.C (f (jet U i))*Polynomial.X
 change (mapRingHom f) (MvPolynomial.eval₂ Polynomial.C
  (fun i:Fin 3=>Polynomial.C (jet S i)+Polynomial.C (jet U i)*Polynomial.X) P) =
  MvPolynomial.eval₂Hom Polynomial.C g
   (MvPolynomial.map f (MvPolynomial.eval₂ MvPolynomial.C
    (fun i=>MvPolynomial.X i+MvPolynomial.C (jet S i)) P))
 rw[MvPolynomial.hom_eval₂,MvPolynomial.eval₂Hom_map_hom]
 change _=MvPolynomial.eval₂Hom (Polynomial.C.comp f) g
  (MvPolynomial.eval₂Hom MvPolynomial.C
   (fun i=>MvPolynomial.X i+MvPolynomial.C (jet S i)) P)
 rw[MvPolynomial.map_eval₂Hom]
 have hl:(mapRingHom f).comp Polynomial.C=Polynomial.C.comp f:=RingHom.ext fun p=>by simp
 have hr:(MvPolynomial.eval₂Hom (Polynomial.C.comp f) g).comp MvPolynomial.C =
   Polynomial.C.comp f:=RingHom.ext fun p=>by simp
 rw[hl,hr]
 congr 1
 funext i
 simp[g,add_comm]

theorem order_of_wronskian_lines(P:Row 3)(S:Polynomial Geom)
  (V:Submodule Geom (Polynomial Geom))[Module.Finite Geom V]{D:ℕ}
  (hr:3≤finrank Geom V)(hd:∀f∈V,f.natDegree≤D)
  (hchar:∀i≤D, ∀j≤D,(i:Geom)=j→i=j)
  (d:ℕ)(h:∀U∈V, ∀j<d,(line P S U).coeff j=0):
  OrderAt P S d:=by
 obtain⟨L,hL,hdir⟩:=Atlas71.Lift.Wronskian.directions V hr hd hchar
 intro m hm
 change d≤ m.degree
 by_contra! hlt
 have hz (x:Geom) (hx:L.eval x≠0):((shiftJet P S).coeff m).eval x=0:=by
  let A:=MvPolynomial.map (evalRingHom x) (shiftJet P S)
  let Q:=MvPolynomial.homogeneousComponent m.degree A
  have hQ:Q=0:=by
   apply(MvPolynomial.homogeneousComponent_isHomogeneous _ _).eq_zero_of_forall_eval_eq_zero
   intro v
   obtain⟨V,hV,hv⟩:=hdir x hx v
   have heval:=congrArg (evalRingHom x) (h V hV m.degree hlt)
   rw[map_zero, ←Polynomial.coeff_map,wr_line_at] at heval
   let along (u:Fin 3→Geom):=
    (MvPolynomial.eval₂ Polynomial.C (fun i=>Polynomial.C (u i)*Polynomial.X) A).coeff
     m.degree
   have hdir:=congrArg along (funext hv)
   have hvanish:along v=0:=hdir.symm.trans heval
   simpa only[along,wr_coeff_line] using hvanish
  have hcoeff:=congrArg (fun F:MvPolynomial (Fin 3) Geom=>F.coeff m) hQ
  simpa[Q,MvPolynomial.coeff_homogeneousComponent,A,MvPolynomial.coeff_map]
   using hcoeff
 have hzero:(shiftJet P S).coeff m=0:=by
  apply eq_zero_of_infinite_isRoot
  refine(finite_setOfPred_isRoot hL).infinite_compl.mono ?_
  intro x hx
  exact hz x hx
 exact MvPolynomial.mem_support_iff.mp hm hzero
end
end P0_9_4
namespace Atlas71.Lift.PoleDirections
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
section
open Polynomial Module
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
noncomputable section
variable{L:Type*} [Field L]

private theorem rank_poly(n:ℕ):
  finrank L (Polynomial.degreeLT L n)=n:=by
 rw[(degreeLTEquiv L n).finrank_eq,finrank_pi_fintype]
 simp

private def shortRem{q:L[X]}(h:q.Monic):
  L[X] →ₗ[L] Polynomial.degreeLT L q.natDegree:=
 (modByMonicHom q).codRestrict _ (fun p=>by
  rw[mem_degreeLT,←degree_eq_natDegree h.ne_zero]
  exact degree_modByMonic_lt p h)

private theorem shortRem_zero{q p:L[X]}(h:q.Monic)
  (hp:shortRem h p=0):q∣p:=
 (mem_ker_modByMonic h).mp (LinearMap.mem_ker.mpr (congrArg Subtype.val hp))

theorem tangent_space{G M₀ M₁:L[X]}(hG:G.Monic)(h₀:M₀.Monic)(h₁:M₁.Monic)
  (W₀ W₁:L[X]):
  ∃V:Submodule L L[X],Module.Finite L V∧3≤finrank L V ∧
   ∀f∈V,f.natDegree≤G.natDegree+M₀.natDegree+M₁.natDegree+2 ∧
    G∣f∧M₀∣derivative (W₀*f)∧M₁∣derivative (W₁*f):=by
 let n:=G.natDegree+M₀.natDegree+M₁.natDegree+3
 let F:=(Polynomial.degreeLT L n).subtype
 let P:=(shortRem hG).comp F
 let Q:=(shortRem h₀).comp (derivative.comp ((LinearMap.mul L L[X] W₀).comp F))
 let R:=(shortRem h₁).comp (derivative.comp ((LinearMap.mul L L[X] W₁).comp F))
 let T:=P.prod (Q.prod R)
 let V:=T.ker.map F
 let e:=Submodule.equivMapOfInjective F (Submodule.subtype_injective _) T.ker
 refine⟨V,Module.Finite.of_surjective e.toLinearMap e.surjective,?_,?_⟩
 · change 3≤finrank L (T.ker.map F)
   refine le_trans (b:=finrank L T.ker) ?_ (le_of_eq e.finrank_eq)
   have hr:=T.finrank_range_add_finrank_ker
   have hp:=Submodule.finrank_le T.range
   rw[rank_poly] at hr
   rw[Module.finrank_prod,Module.finrank_prod,rank_poly,rank_poly,rank_poly] at hp
   unfold n at hr
   have aux (a b r s t:ℕ) (h:a+b=r+s+t+3) (k:a≤r+(s+t)):3≤b:=by omega
   exact aux _ _ _ _ _ hr hp
 · rintro _ ⟨p,hp,rfl⟩
   have hT:=LinearMap.mem_ker.mp hp
   have hP:P p=0:=congrArg Prod.fst hT
   have hQ:Q p=0:=congrArg (fun t=>t.2.1) hT
   have hR:R p=0:=congrArg (fun t=>t.2.2) hT
   refine⟨?_,shortRem_zero hG hP,shortRem_zero h₀ hQ,shortRem_zero h₁ hR⟩
   by_cases hf:F p=0
   · rw[hf,natDegree_zero];omega
   have hd:=(natDegree_lt_iff_degree_lt hf).mpr (mem_degreeLT.mp p.2)
   unfold n at hd
   omega

theorem match_at{U:L[X]}{β:L}{e:ℕ}
  (hc:∀n:ℕ,0<n→n<e→(n:L)≠0)
  (hd:(Polynomial.X-Polynomial.C β)^(e-1)∣derivative U):
  (Polynomial.X-Polynomial.C β)^e∣U-Polynomial.C (U.eval β):=by
 have dt:=map_dvd (taylorEquiv β) hd
 rw[map_pow] at dt
 change (taylor β (Polynomial.X-Polynomial.C β))^(e-1)∣taylor β (derivative U) at dt
 rw[taylor_X_sub_C,taylor_derivative,X_pow_dvd_iff] at dt
 suffices h:(taylorEquiv β) ((Polynomial.X-Polynomial.C β)^e)∣(taylorEquiv β) (U-Polynomial.C (U.eval β)) from by
  simpa only[AlgEquiv.symm_apply_apply] using map_dvd (taylorEquiv β).symm h
 rw[map_pow]
 change (taylor β (Polynomial.X-Polynomial.C β))^e∣taylor β (U-Polynomial.C (U.eval β))
 rw[taylor_X_sub_C,map_sub,taylor_C,X_pow_dvd_iff]
 intro i hi
 rw[coeff_sub]
 cases i with
 | zero=>simp[taylor_coeff_zero]
 | succ i=>
  have h:=dt i (by omega)
  rw[coeff_derivative] at h
  have hn:(i:L)+1≠0:=by simpa only[Nat.cast_succ] using hc (i+1) (by omega) hi
  simpa[coeff_C] using (mul_eq_zero.mp h).resolve_right hn

end
end
section
open Polynomial Module Finset
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
section
noncomputable section
variable{L:Type*} [Field L][IsAlgClosed L]

def excess(H:L[X]):L[X]:=
 ∏x∈H.roots.toFinset,(Polynomial.X-Polynomial.C x)^(H.roots.count x-1)

theorem excess_monic(H:L[X]):(excess H).Monic:=
 monic_prod_of_monic _ _ fun x _=>(monic_X_sub_C x).pow _

theorem excess_degree{H:L[X]}(hm:H.Monic):
  (excess H).natDegree+H.roots.toFinset.card=H.natDegree:=by
 unfold excess
 rw[natDegree_prod_of_monic _ _ (fun x _=>(monic_X_sub_C x).pow _)]
 simp only[natDegree_pow,natDegree_X_sub_C,mul_one]
 have he: ∑x∈H.roots.toFinset,H.roots.count x=H.natDegree:=
  (Multiset.toFinset_sum_count_eq H.roots).trans (IsAlgClosed.splits H).natDegree_eq_card_roots.symm
 have hs: ∑x∈H.roots.toFinset,(H.roots.count x-1+1) =
   ∑x∈H.roots.toFinset,H.roots.count x:=by
  refine sum_congr rfl fun x hx=>Nat.sub_add_cancel ?_
  exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hx)
 rw[sum_add_distrib,he] at hs
 simpa using hs

theorem factorization{H:L[X]}(hm:H.Monic):
  H= ∏x∈H.roots.toFinset,(Polynomial.X-Polynomial.C x)^H.roots.count x:=by
 have ht:=(IsAlgClosed.splits H).eq_prod_roots
 rw[hm.leadingCoeff,map_one,one_mul,Finset.prod_multiset_map_count] at ht
 exact ht

theorem root_factor{H:L[X]}(hm:H.Monic){x:L}(hx:x∈H.roots.toFinset):
  ∃N:L[X],H=(Polynomial.X-Polynomial.C x)^H.roots.count x*N ∧
   IsCoprime ((Polynomial.X-Polynomial.C x)^H.roots.count x) N:=by
 let F:=fun y=>(Polynomial.X-Polynomial.C y)^H.roots.count y
 refine⟨∏y∈H.roots.toFinset.erase x,F y,?_,?_⟩
 · exact(factorization hm).trans (Finset.mul_prod_erase _ F hx).symm
 · refine IsCoprime.prod_right fun y hy=> ?_
   exact(Polynomial.pairwise_coprime_X_sub_C (Function.injective_id (α:=L))
    (Finset.mem_erase.mp hy).1.symm).pow

def fits(H B A U:L[X]):Prop:=
 ∀x∈H.roots.toFinset, ∃a:L,
  (Polynomial.X-Polynomial.C x)^H.roots.count x∣B^2*U+C a*A

private theorem close_shift{R:Type*} [CommRing R]{D H A B U q r a:R}
  (hq:q*A+r*H=1)(h:D∣H)(h':D∣(-q*B^2)*U-a):
  D∣B^2*U+a*A:=by
 have eq:B^2*U+a*A=r*H*(B^2*U)-((-q*B^2)*U-a)*A:=by
  linear_combination -(B^2*U)*hq
 rw[eq]
 exact dvd_sub ((h.mul_left r).mul_right (B^2*U)) (h'.mul_right A)

theorem fit_of_excess{H A B U q r:L[X]}(hm:H.Monic)
  (hc:∀n:ℕ,0<n→n≤H.natDegree→(n:L)≠0)
  (hq:q*A+r*H=1)
  (hd:excess H∣derivative ((-q*B^2)*U)):fits H B A U:=by
 intro x hx
 let F:=(-q*B^2)*U
 have de:(Polynomial.X-Polynomial.C x)^(H.roots.count x-1)∣derivative F:=
  dvd_trans (Finset.dvd_prod_of_mem (fun y=>(Polynomial.X-Polynomial.C y)^(H.roots.count y-1)) hx) hd
 have le:H.roots.count x≤H.natDegree:=by
  rw[(IsAlgClosed.splits H).natDegree_eq_card_roots]
  exact Multiset.count_le_card _ _
 have he:=match_at (e:=H.roots.count x) (β:=x) (U:=F) (fun n hn hn'=>hc n hn (by omega)) de
 obtain⟨N,eq,_⟩:=root_factor hm hx
 have dH:(Polynomial.X-Polynomial.C x)^H.roots.count x∣H:=⟨N,eq⟩
 refine⟨F.eval x,?_⟩
 exact close_shift (B:=B) (U:=U) hq dH he


theorem many_directions(G:L[X])(H B A:Fin 2→ L[X]){b:ℕ}(hG:G.Monic)
  (hm:∀i,(H i).Monic)
  (hc:∀i, ∀n:ℕ,0<n→n≤(H i).natDegree→(n:L)≠0)
  (ha:∀i,IsCoprime (A i) (H i))
  (hb:∀i,(H i).natDegree≤b+(H i).roots.toFinset.card):
  ∃V:Submodule L L[X],Module.Finite L V∧3≤finrank L V ∧
   ∀U∈V,U.natDegree≤G.natDegree+2*b+2 ∧
     G∣U∧ ∀i,fits (H i) (B i) (A i) U:=by
 obtain⟨q₀,r₀,h₀⟩:=ha 0
 obtain⟨q₁,r₁,h₁⟩:=ha 1
 obtain⟨V,hV,hr,h⟩:=tangent_space hG (excess_monic (H 0)) (excess_monic (H 1))
  (-q₀*B 0^2) (-q₁*B 1^2)
 refine⟨V,hV,hr,?_⟩
 intro U hu
 obtain⟨hd,hg,d₀,d₁⟩:=h U hu
 refine⟨?_,hg,?_⟩
 · have:=hb 0
   have:=hb 1
   have:=excess_degree (hm 0)
   have:=excess_degree (hm 1)
   omega
 intro i
 fin_cases i
 · exact fit_of_excess (hm 0) (hc 0) h₀ d₀
 exact fit_of_excess (hm 1) (hc 1) h₁ d₁

theorem merge{H:L[X]}(hm:H.Monic){n:ℕ}{finalPoly:L[X]}
  (h:∀x∈H.roots.toFinset, ∀N:L[X],
   H=(Polynomial.X-Polynomial.C x)^H.roots.count x*N→IsCoprime ((Polynomial.X-Polynomial.C x)^H.roots.count x) N →
   0<H.roots.count x→((Polynomial.X-Polynomial.C x)^H.roots.count x)^n∣finalPoly):
  H^n∣finalPoly:=by
 have hp:H^n= ∏x∈H.roots.toFinset,((Polynomial.X-Polynomial.C x)^H.roots.count x)^n:=by
  rw[Finset.prod_pow, ←factorization hm]
 rw[hp]
 have cop (x y:L) (e:x≠y):IsCoprime (Polynomial.X-Polynomial.C x) (Polynomial.X-Polynomial.C y):=
  Polynomial.pairwise_coprime_X_sub_C (Function.injective_id (α:=L)) e
 apply Finset.prod_dvd_of_coprime (fun x _ y _ hxy=>((cop x y hxy).pow).pow)
 intro x hx
 obtain⟨N,e,c⟩:=root_factor hm hx
 exact h x hx N e c (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hx))

end
end
section
noncomputable section
variable{L:Type*} [Field L][IsAlgClosed L]

theorem count_le_of_product{H M:L[X]}{S:Finset L}{b:ℕ}
  (hm:H.Monic)(he:H=M*∏x∈S,(Polynomial.X-Polynomial.C x))(hb:M.natDegree≤b):
  H.natDegree≤b+H.roots.toFinset.card:=by
 have sub:S⊆H.roots.toFinset:=by
  intro x hx
  rw[Multiset.mem_toFinset,mem_roots hm.ne_zero,←dvd_iff_isRoot]
  rw[he]
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hx) _
 calc
  H.natDegree≤M.natDegree+(∏x∈S,(Polynomial.X-Polynomial.C x)).natDegree:=by
   conv_lhs=>rw[he]
   exact natDegree_mul_le
  _≤b+H.roots.toFinset.card:=by
   rw[natDegree_prod_of_monic _ _ (fun x _=>monic_X_sub_C x)]
   apply Nat.add_le_add hb
   simpa using Finset.card_le_card sub

end
end
end
end Atlas71.Lift.PoleDirections
namespace Atlas71.Lift
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
noncomputable section
open K1 (I K p)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift nodeL seedPair MarkResidues residueAt)
open Koala6971.Order2 (Source2)
open Koala7000.Plucker Koala7054.Contact
open scoped Classical
open K1_13 (OrderAt)
open P0_9_4 (line order_of_wronskian_lines)
open FrobeniusLocator (locator locator_natDegree locator_monic locator_eval_zero)

variable{h n C b:ℕ}{D:PoleData h}{Crt:CRTLift D}{i:Fin 2}
variable{z:K}{f:Polynomial K}{P:Source2}{T U:Polynomial L}{j:ℕ}

def Admissible(D:PoleData h)(z:K)(U:Polynomial L)(i:Fin 2):=
 PoleDirections.fits (D.block i) (residueAt D i (seedPair z i)) (D.offset i*D.constant i) U

lemma protectedAt.atDistinct
  (hp:protectedAt (D.block i) (singleLift i Crt) n T P)
  (hr:MarkResidues D z f)(hl:StrongLower z (liftPoly f) i j P)
  (hu:Admissible D z U i):
  (D.block i)^n∣T*atL ((tangent U)^[j] P) z (liftPoly f):=by
 apply PoleDirections.merge (D.monic i)
 intro x hx N he hc hepos
 obtain⟨a,ha⟩:=hu x hx
 exact hp.atMovingRoot hr hl he hc hepos ha

lemma Motion.controls_distinct(m:Motion (D.block i) C b)
  (hv:validAt (D.block i) (singleLift i Crt) n P)
  (a:ℕ)(hr:MarkResidues D z f)(hu:Admissible D z U i)
  (hl:StrongLower z (liftPoly f) i j ((src i)^[a] P)):
  (D.block i)^n∣m.weight a*atL ((tangent U)^[j] ((src i)^[a] P)) z (liftPoly f):=by
 have hp:=(protectedAt.start hv).seed_step m.clear i a
 rw[one_mul] at hp
 exact hp.atDistinct hr hl hu

lemma pole_cast_inj{d:ℕ}(hd:d<p):
  ∀i≤d, ∀j≤d,(i:L)=j→i=j:=by
 let:CharP L p:=charP_of_injective_ringHom (algebraMap K L).injective p
 have helper (i j:ℕ) (hj:j≤d) (h:(j:L)=i):j≤ i:=by
  by_contra! lt
  have hz:((j-i:ℕ):L)=0:=by rw[Nat.cast_sub lt.le,h,sub_self]
  exact Nat.not_dvd_of_pos_of_lt (by omega) (show j-i<p by omega)
   ((CharP.cast_eq_zero_iff L p _).mp hz)
 intro i hi j hj eq
 exact Nat.le_antisymm (helper _ _ hi eq) (helper _ _ hj eq.symm)

end
end
section
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv polyCoeffDeriv_coeff)
open K1 (I K p)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift nodeL seedPair MarkResidues residueAt)
open Koala6971.Order2 (Source2 RawSource2 hasse2 hasse2_add hasse2_mul hasse2_C hasse2_map evalSeedAt)
open Koala7000.Plucker Koala7054.Contact
open scoped Classical

open Koala6971.Order2 (physical2)
open K1 (node)
open K1_13 (OrderAt)
open P0_9_4 (line eval_line coeff_contact order_of_locator_lines)
open FrobeniusLocator (locator locator_natDegree locator_monic locator_eval_zero)
variable{D w t u A₀ A₁ k W m τ C q:ℕ}{P:Source2}
variable{word:I→ L}{S T:ℕ}{z:K}{f:Polynomial K}
variable{h a b n v j:ℕ}{Dpole:PoleData h}{Crt:CRTLift Dpole}
variable{U:Polynomial L}

lemma pole_order_distinct(m₀:Motion (Dpole.block 0) C q)(m₁:Motion (Dpole.block 1) C q)
  (hres:MarkResidues Dpole z f)
  (h0:P∈singleBlockPoleSliceSpace Crt 0 n 0)
  (h1:P∈singleBlockPoleSliceSpace Crt 1 n 0)
  (hu:∀i,Admissible Dpole z U i)(hc:C≤τ)(hcost:τ*j+C*(a+b)≤v)
  (ih:∀r<j, ∀l d,τ*r+C*(l+d)≤v →
   OrderAt (specialize (mixed l d P) z) (liftPoly f) (r+1)):
  ((Dpole.block 0)^n*(Dpole.block 1)^n) ∣
   (m₀.weight a*m₁.weight b)*atL ((tangent U)^[j] (mixed a b P)) z (liftPoly f):=by
 apply Dpole.coprime.pow.mul_dvd
 · have hkeep:=keep_slice h0 b
   rw[show K1_14_1.otherBlock 0=1 by decide] at hkeep
   have he:=validAt.of_high hkeep (a:=0) le_rfl
   rw[Function.iterate_zero_apply] at he
   rw[mixed,(seed_comm 1 0).iterate_iterate b a,mul_comm (m₀.weight a),mul_assoc]
   apply dvd_mul_of_dvd_right _ _
   apply m₀.controls_distinct he a hres (hu 0)
   intro r l hr hl
   rw[←Function.iterate_add_apply,(seed_comm 0 1).iterate_iterate (l+a) b]
   exact ih r hr (l+a) b (lower_price hc hl hcost).1
 · have hkeep:=keep_slice h1 a
   rw[show K1_14_1.otherBlock 1=0 by decide] at hkeep
   have he:=validAt.of_high hkeep (a:=0) le_rfl
   rw[Function.iterate_zero_apply] at he
   rw[mul_assoc]
   apply dvd_mul_of_dvd_right _ _
   apply m₁.controls_distinct he b hres (hu 1)
   intro r l hr hl
   rw[←Function.iterate_add_apply]
   exact ih r hr a (l+b) (lower_price hc hl hcost).2

theorem order_motion_distinct(m₀:Motion (Dpole.block 0) C q)(m₁:Motion (Dpole.block 1) C q)
  (hP:P∈TriWeightedAmbient D w t u A₀ A₁ k W)(hk:2≤k)
  (hW:0<W)(hp:P∈physical2 word S)(hdeg:(liftPoly f).natDegree≤k)
  (hits:Finset I)(hcard:T≤hits.card)
  (hhits:∀j∈hits,(liftPoly f).eval (nodeL j)=word j)
  (hres:MarkResidues Dpole z f)(hnode:∀i j,(Dpole.block i).eval (nodeL j)≠0)
  (h0:P∈singleBlockPoleSliceSpace Crt 0 n 0)
  (h1:P∈singleBlockPoleSliceSpace Crt 1 n 0)
    
  {b₀:ℕ}(hsize:T+2*b₀+2≤k+τ)(hsmall:h<p)(hspan:T+2*b₀+2<p)
  (hroots:∀i,(Dpole.block i).natDegree≤b₀+(Dpole.block i).roots.toFinset.card)(hl:6≤C)(hc:C≤τ)(hv:v<6*p)
  (hbase:W+v≤S*T+2*h*n)
  (hcost:τ*m+C*(a+b)≤v):
  OrderAt (specialize (mixed a b P) z) (liftPoly f) (m+1):=by
 let B:=Dpole.block 0^n*Dpole.block 1^n
 have hn₀:=(Dpole.monic 0).ne_zero
 have hn₁:=(Dpole.monic 1).ne_zero
 have hB:B≠0:=mul_ne_zero (pow_ne_zero _ hn₀) (pow_ne_zero _ hn₁)
 have hd:B.natDegree=2*h*n:=by
  rw[show B=_ from rfl,Polynomial.natDegree_mul (pow_ne_zero _ hn₀) (pow_ne_zero _ hn₁),
   Polynomial.natDegree_pow,Polynomial.natDegree_pow,Dpole.degree,Dpole.degree]
  ring
 have hn (i:I):B.eval (nodeL i)≠0:=by
  rw[show B=_ from rfl,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_pow]
  exact mul_ne_zero (pow_ne_zero _ (hnode 0 i)) (pow_ne_zero _ (hnode 1 i))
 obtain⟨A,hsub,hcardA⟩:=Finset.exists_subset_card_eq hcard
 let R:=locator nodeL A
 have hR:R≠0:=(locator_monic nodeL A).ne_zero
 have hlen:R.natDegree=T:=(locator_natDegree _ _).trans hcardA
 let:CharP L p:=charP_of_injective_ringHom (algebraMap K L).injective p
 have hh₀ (i) (u:ℕ) (hu:0<u) (ht:u≤(Dpole.block i).natDegree):(u:L)≠0:=by
  rw[Dpole.degree] at ht
  exact fun cz=>Nat.not_dvd_of_pos_of_lt hu (lt_of_le_of_lt ht hsmall)
   ((CharP.cast_eq_zero_iff L p _).mp cz)
 obtain⟨V,fh,rank,hvDir⟩:=PoleDirections.many_directions R Dpole.block
  (fun i=>residueAt Dpole i (seedPair z i)) (fun i=>Dpole.offset i*Dpole.constant i)
  (locator_monic nodeL A) Dpole.monic hh₀ Dpole.determinant hroots
 letI:=fh
 have hdV (U) (hu:U∈V):U.natDegree≤T+2*b₀+2:=(hvDir U hu).1.trans (by omega)
 have hz (s:ℕ):∀l d,τ*s+C*(l+d)≤v →
   OrderAt (specialize (mixed l d P) z) (liftPoly f) (s+1):=by
  induction s using Nat.strong_induction_on with
  | ind s ih=>
   intro l d hs
   apply P0_9_4.order_of_wronskian_lines _ _ V rank hdV (pole_cast_inj hspan)
   intro U hu j hj
   have hjm:j≤ s:=Nat.le_of_lt_succ hj
   have hjt:=Nat.mul_le_mul_left τ hjm
   have hc':τ*j+C*(l+d)≤v:=by omega
   have hjp:j<p:=by
    have:=Nat.mul_le_mul_right j (hl.trans hc)
    omega
   have hU:=(hdV U hu).trans hsize
   have hr:R∣U:=(hvDir U hu).2.1
   have hmatch:∀i,Admissible Dpole z U i:=(hvDir U hu).2.2
   have he:atL ((tangent U)^[j] (mixed l d P)) z (liftPoly f)=0:=by
    apply zero_order (mixed_amb hP l d) hk hW (mixed_phys hp l d) hdeg A hcardA
     (fun i hi=>hhits i (hsub hi)) hB (mul_ne_zero (m₀.weight_ne l) (m₁.weight_ne d))
     hn hr hU (pole_order_distinct m₀ m₁ hres h0 h1 hmatch hc hc' (fun r hr=>ih r (by omega)))
    rw[hd,Polynomial.natDegree_mul (m₀.weight_ne l) (m₁.weight_ne d)]
    have:=m₀.weight_cost l
    have:=m₁.weight_cost d
    rw[Nat.mul_add] at hc'
    omega
   rw[tangent_value] at he
   exact(mul_eq_zero.mp he).resolve_left (factorial_regular hjp).ne_zero
 exact hz m a b hcost

end
end
end Atlas71.Lift
