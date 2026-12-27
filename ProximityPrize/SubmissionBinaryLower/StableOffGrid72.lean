import ProximityPrize.SubmissionBinaryLower.GridData72
import ProximityPrize.SubmissionBinaryLower.GroupOfZeroMiddleHybridProfile6407

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
open Polynomial B6407Table4Common B6402HardFactor B6402MixedDegree AlphaTerminalLog6430
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open B6401Params (wY)
open B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6407GradedShear
open B6401ListAndMCA (evalZBiPoly)
open scoped Classical
set_option maxHeartbeats 750000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "jK" => algebraMap K L

section
variable {k:Type} [Field k] [CharP k 2]
private noncomputable def pos72 (z:k) (x:(AlgebraicClosure k)): k[X][X] →+* (AlgebraicClosure k) :=
 (evalRingHom x).comp ((Polynomial.mapRingHom (algebraMap k (AlgebraicClosure k))).comp (Polynomial.mapRingHom (evalRingHom z)))
private theorem posAt72 (z:k) (x:(AlgebraicClosure k)) (p:k[X]):
 pos72 z x (C p)=(algebraMap k (AlgebraicClosure k)) (p.eval z):=by
 simp [pos72]

private theorem far72 (a b:k[X][X]) (an:a≠0)
 (cp:∀ P:k[X][X],P∣a → P∣b → IsUnit P):
 resultant a b a.natDegree b.natDegree≠0:=by
 let J:=FractionRing k[X]
 let j:=algebraMap k[X] J
 have ji:Function.Injective j:=IsFractionRing.injective _ _
 intro z
 have e:=congrArg j z
 rw[map_zero,←resultant_map_map] at e
 rw[←natDegree_map_eq_of_injective ji a,←natDegree_map_eq_of_injective ji b] at e
 apply (resultant_eq_zero_iff.mp e).2
 apply EuclideanDomain.isCoprime_of_dvd
 ·exact fun h => ((Polynomial.map_ne_zero_iff ji).mpr an) h.1
 intro p hp pn hd he
 letI:NormalizedGCDMonoid k[X]:=Classical.choice inferInstance
 let P:=(IsLocalization.integerNormalization (nonZeroDivisors k[X]) p).primPart
 have pd:P.map j∣p:=by
  obtain ⟨c,cn,eq⟩:=IsLocalization.integerNormalization_spec (nonZeroDivisors k[X]) p
  have cn':j (c:k[X])≠0:=fun h => (nonZeroDivisors.ne_zero cn) (ji (h.trans (map_zero j).symm))
  rw[Algebra.smul_def,Polynomial.algebraMap_apply] at eq
  change (IsLocalization.integerNormalization (nonZeroDivisors k[X]) p).map j =
    C (j c)*p at eq
  have factor:=congrArg (Polynomial.map j)
   (eq_C_content_mul_primPart (IsLocalization.integerNormalization (nonZeroDivisors k[X]) p))
  rw[eq,Polynomial.map_mul,Polynomial.map_C] at factor
  have d₀:P.map j∣C (j c)*p:=by rw[factor]; exact dvd_mul_left _ _
  exact (isUnit_C.mpr (isUnit_iff_ne_zero.mpr cn')).dvd_mul_left.mp d₀
 have Pprim:P.IsPrimitive:=isPrimitive_primPart _
 have d₀:P∣a:=Pprim.dvd_of_fraction_map_dvd_fraction_map («K»:=J) (pd.trans hd)
 have d₁:P∣b:=Pprim.dvd_of_fraction_map_dvd_fraction_map («K»:=J) (pd.trans he)
 exact hp (isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart (R:=k[X]) pn (cp P d₀ d₁))

private theorem limit72 {h:ℕ} (a:k[X][X]) (ha:seedDegree a≤h):
 B6401KerD2.wdegBi 0 a≤h:=by
 apply (B6401KerD2.wdegBi_le_iff 0 h a).mpr
 intro j i nz
 simpa only [Nat.mul_zero,Nat.add_zero] using (le_natDegree_of_ne_zero nz).trans ((seedDegree_le _ _).mp ha j)

/-- After excluding the leading and resultant zeros, all specialized common roots belong to the generic gcd. -/
private theorem pair72 {a b:k[X][X]} (an:a≠0) (h:ℕ)
  (ha:seedDegree a≤h) (hb:seedDegree b≤h):
  ∃ (g:k[X][X]) (E:Finset k),g≠0 ∧ g∣a ∧ g∣b ∧ seedDegree g≤h ∧
   E.card≤(a.natDegree+b.natDegree+1)*h ∧
   ∀ z∉E,∀ x:(AlgebraicClosure k),pos72 z x a=0 → pos72 z x b=0 → pos72 z x g=0:=by
 by_cases bn:b=0
 ·exact ⟨a,∅,an,dvd_refl _,by rw[bn];exact dvd_zero _,ha,by simp,fun _ _ _ x _=>x⟩
 letI:NormalizedGCDMonoid k[X][X]:=Classical.choice inferInstance
 let g:=gcd a b
 obtain ⟨u,v,au,bv,rel⟩:=extract_gcd a b
 change a=g*u at au
 change b=g*v at bv
 have gn:g≠0:=fun z=>an (by rw[au,z,zero_mul])
 have un:u≠0:=fun z=>an (by rw[au,z,mul_zero])
 have vn:v≠0:=fun z=>bn (by rw[bv,z,mul_zero])
 have ag:=ha
 have bg:=hb
 rw[au,seedDegree_mul gn un] at ag
 rw[bv,seedDegree_mul gn vn] at bg
 let R:=resultant u v u.natDegree v.natDegree
 have rn:R≠0:=far72 u v un (fun P du dv=>isUnit_of_dvd_unit (dvd_gcd du dv) rel)
 let T:=u.leadingCoeff*R
 have tn:T≠0:=mul_ne_zero (leadingCoeff_ne_zero.mpr un) rn
 refine ⟨g,T.roots.toFinset,gn,⟨u,au⟩,⟨v,bv⟩,by omega,?_,?_⟩
 ·apply (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
  have lu:seedDegree u≤h:=by omega
  have lv:seedDegree v≤h:=by omega
  have cu:=(seedDegree_le _ _).mp lu u.natDegree
  rw[coeff_natDegree] at cu
  have bound:=B6401KerD2.natDegree_resultant_le_wdegBi 0 h h u.natDegree v.natDegree
    u v (limit72 u lu) (limit72 v lv) le_rfl le_rfl
  simp only [Nat.mul_zero,Nat.sub_zero] at bound
  change R.natDegree≤v.natDegree*h+u.natDegree*h at bound
  have gu:u.natDegree≤a.natDegree:=natDegree_le_of_dvd ⟨g,by rw[au,mul_comm]⟩ an
  have gv:v.natDegree≤b.natDegree:=natDegree_le_of_dvd ⟨g,by rw[bv,mul_comm]⟩ bn
  have c1:=Nat.mul_le_mul_right h gu
  have c2:=Nat.mul_le_mul_right h gv
  rw[add_mul,add_mul,one_mul]
  exact (natDegree_mul_le (p:=u.leadingCoeff) (q:=R)).trans (by omega)
 intro z hz x za zb
 have non:T.eval z≠0:=fun w=>hz (Multiset.mem_toFinset.mpr ((mem_roots tn).mpr w))
 simp only [T,eval_mul,mul_ne_zero_iff] at non
 by_contra ng
 rw[au,map_mul] at za
 rw[bv,map_mul] at zb
 have zu:=(mul_eq_zero.mp za).resolve_left ng
 have zv:=(mul_eq_zero.mp zb).resolve_left ng
 by_cases du:u.natDegree=0
 ·have lc:u=C u.leadingCoeff:=by rw[leadingCoeff,du];exact eq_C_of_natDegree_eq_zero du
  rw[lc,posAt72] at zu
  exact non.1 ((algebraMap k (AlgebraicClosure k)).injective (zu.trans (map_zero (algebraMap k (AlgebraicClosure k))).symm))
 obtain ⟨p,q,_,_,eq⟩:=exists_mul_add_mul_eq_C_resultant u v le_rfl le_rfl (Or.inl du)
 have zz:=congrArg (pos72 z x) eq
 rw[map_add,map_mul,map_mul,zu,zv,zero_mul,zero_mul,add_zero,posAt72] at zz
 exact non.2 ((algebraMap k (AlgebraicClosure k)).injective (zz.symm.trans (map_zero (algebraMap k (AlgebraicClosure k))).symm))

end

/-- Remove the grid factors without affecting any common zero away from the grid. -/
private theorem strip72 (g:K[X][X]) (gn:g≠0) :
 ∃ H:K[X][X],H≠0∧H∣g∧(∀ i:I,H.eval (C (BinaryIRSProfile.domain i))≠0)∧
  ∀ (z:K) (x:L),(∀ i:I,x≠jK (BinaryIRSProfile.domain i)) → pos72 z x g=0 → pos72 z x H=0:=by
 by_cases ok:∀ i:I,g.eval (C (BinaryIRSProfile.domain i))≠0
 ·exact ⟨g,gn,dvd_refl _,ok,fun _ _ _ e=>e⟩
 push Not at ok
 obtain ⟨i,zi⟩:=ok
 let P:K[X][X]:=Polynomial.X-C (C (BinaryIRSProfile.domain i))
 obtain ⟨v,eq⟩:P∣g:=dvd_iff_isRoot.mpr zi
 have vn:v≠0:=fun z=>gn (by rw[eq,z,mul_zero])
 have pn:P≠0:=fun z=>gn (by rw[eq,z,zero_mul])
 have dv:v.natDegree<g.natDegree:=by
  rw[eq,natDegree_mul pn vn]
  simp [P]
 obtain ⟨H,hn,hd,hi,hold⟩:=strip72 v vn
 refine ⟨H,hn,hd.trans ⟨P,by rw[eq,mul_comm]⟩,hi,?_⟩
 intro z x away atg
 rw[eq,map_mul] at atg
 apply hold z x away
 apply (mul_eq_zero.mp atg).resolve_left
 simpa [P,pos72,sub_eq_zero] using away i
termination_by g.natDegree

private theorem gridDvd72 {u₀ u₁:I→ K} {q:ℕ} (f:Model u₀ u₁ q) (H:K[X][X])
  (a:H∣(f.F.coeff 1).coeff 4) (b:H∣(f.F.coeff 1).coeff 2)
  (c:H∣(f.F.coeff 1).coeff 0):C H∣f.F.coeff 1:=by
 have f2:f.F.coeff 2=0:=coeff_eq_zero_of_natDegree_lt (by rw[f.slope];decide)
 have dz:dXBi (0:BiPoly (Polynomial K))=0:=by ext j i;simp[coeff_dXBi]
 have even:(f.F.coeff 1).derivative=0:=by
  have h:=congrArg (fun g:ContactPoly (Polynomial K) => g.coeff 2) f.invariant
  simpa [coeff_contactDeriv,f2,dz] using h
 have first:(f.F.coeff 1).coeff 1=0:=by
  have h:=congrArg (fun t:K[X][X][X] => t.coeff 0) even
  simpa [coeff_derivative] using h
 have third:(f.F.coeff 1).coeff 3=0:=by
  have h:=congrArg (fun t:K[X][X][X] => t.coeff 2) even
  simpa only [coeff_derivative,show 2+1=3 by decide,Nat.cast_ofNat,CharTwo.two_eq_zero,zero_add,mul_one,coeff_zero] using h
 rw[C_dvd_iff_dvd_coeff]
 intro i
 by_cases hi:i≤4
 ·interval_cases i
  ·exact c
  ·rw[first];exact dvd_zero _
  ·exact b
  ·rw[third];exact dvd_zero _
  ·exact a
 rw[coeff_eq_zero_of_natDegree_lt (by rw[f.quartic];omega)]
 exact dvd_zero _

theorem stable_offgrid72 : StableOffGrid72:=by
 intro u₀ u₁ q f weightHi height
 let A:=fun j=>(f.F.coeff 1).coeff j
 have an:A 4≠0:=by
  change (f.F.coeff 1).coeff 4≠0
  rw[←f.quartic,coeff_natDegree]
  apply leadingCoeff_ne_zero.mpr
  rw[←f.slope,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr f.irreducible.ne_zero
 have size (i:ℕ) (nz:A i≠0):(A i).natDegree+i*1048575+1048574≤5660000:=by
  have W:=(wdeg_le_iff wY f.WF f.F).mp f.fw.le 1 i (A i).natDegree
    (by change (A i).coeff _≠0;rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr nz)
  exact W.trans weightHi
 have bound (i:ℕ):seedDegree (A i)≤42*q:=(seedDegree_le _ _).mpr
  (fun t=>coefficient_mixed_height _ _ _ 1 i t height)
 have da:(A 4).natDegree≤417126:=by have:=size 4 an;omega
 have db:(A 2).natDegree≤2514276:=by
  by_cases z:A 2=0
  ·simp[z]
  have:=size 2 z
  omega
 have dc:(A 0).natDegree≤4611426:=by
  by_cases z:A 0=0
  ·simp[z]
  have:=size 0 z
  omega
 obtain ⟨g,E,gn,ga,gb,gh,ec,gz⟩:=pair72 an _ (bound 4) (bound 2)
 obtain ⟨t,F,tn,tg,tc,th,fc,tz⟩:=pair72 gn _ gh (bound 0)
 obtain ⟨H,hn,ht,hi,hz⟩:=strip72 t tn
 have dg:=natDegree_le_of_dvd ga an
 have hA:=ht.trans (tg.trans ga)
 have dh:=(natDegree_le_of_dvd hA an).trans da
 have he:seedDegree H≤42*q:=by
  obtain ⟨v,hv⟩:=ht
  have vn:v≠0:=fun z=>tn (by rw[hv,z,mul_zero])
  rw[hv,seedDegree_mul hn vn] at th
  omega
 let T:=E∪F∪H.leadingCoeff.roots.toFinset
 have hT:T.card≤499999000*q:=by
  have lc:=(seedDegree_le _ _).mp he H.natDegree
  rw[coeff_natDegree] at lc
  apply (Finset.card_union_le _ _).trans
  apply (Nat.add_le_add (Finset.card_union_le _ _) ((Multiset.toFinset_card_le _).trans (card_roots' _))).trans
  apply (Nat.add_le_add (Nat.add_le_add ec fc) lc).trans
  rw[←add_mul,←Nat.mul_assoc,←add_mul]
  exact Nat.mul_le_mul_right _ (by omega)
 refine ⟨T,hT,?_⟩
 intro z notin P Az d
 simp only [T,Finset.mem_union,not_or] at notin
 have el:H.leadingCoeff.eval z≠0:=fun s=> notin.2
  (Multiset.mem_toFinset.mpr ((mem_roots (leadingCoeff_ne_zero.mpr hn)).mpr s))
 have zn:H.map (evalRingHom z)≠0:=leadingCoeff_ne_zero.mp
   (by rw[leadingCoeff_map_of_leadingCoeff_ne_zero _ el]; exact el)
 have cn:d.D.gj 0=(A 0).map (evalRingHom z):=by
  have even:d.D.f1.coeff 0=d.D.gj 0:=by simpa using d.D.f1_coeff_even 0
  have eq:d.D.f1=(evalZContact f.F z).coeff 1:=by
   rw[←d.contact]
   unfold KerD45Data.f1
   rfl
  rw[←even,eq]
  simp only[A,evalZContact,evalZBiPoly,Polynomial.coeff_map,Polynomial.coe_mapRingHom]
 have zhn:(H.map (evalRingHom z)).map jK≠0:=(Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr zn
 have incl:offGrid72 d.D⊆((H.map (evalRingHom z)).map jK).roots.toFinset:=by
  intro x hx
  obtain ⟨ax,cx,bx,away⟩:=Finset.mem_filter.mp hx
  have na:(d.D.gj 2).map jK≠0:=(Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr d.D.g2_ne_zero
  have aa:=(mem_roots na).mp (Multiset.mem_toFinset.mp ax)
  rw[d.leading_specialization] at aa
  rw[d.middle_specialization] at bx
  rw[cn] at cx
  exact Multiset.mem_toFinset.mpr ((mem_roots zhn).mpr
    (hz z x away (tz z notin.1.2 x (gz z notin.1.1 x aa bx) cx)))
 refine ⟨H,hn,hi,dh,?_,(seedDegree_le _ _).mp he,gridDvd72 f H hA (ht.trans (tg.trans gb)) (ht.trans tc)⟩
 exact (Finset.card_le_card incl).trans ((Multiset.toFinset_card_le _).trans
  ((card_roots' _).trans (natDegree_map_le.trans natDegree_map_le)))

end ProximityPrize.SubmissionBinaryLower.B6407NativeLabelAssembly
