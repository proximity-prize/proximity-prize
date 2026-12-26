/- Private 64.70 positive soundness proof. Apache-2.0, Proximity Prize Contributors; #913 4456876687b36f168dbb89ba3944d5de01f152f1 and previous own #910-derived original proof. -/
/- Copyright (c) 2026 Proximity Prize Contributors. Apache-2.0. Reuses the generic checked Goodman67 quadratic primary interpolation, submitted root order and weighted resultant lemmas, rebound to the #910 canonical proof modules. -/
import ProximityPrize.SubmissionBinaryLower.GroupOfRegularSystem
import ProximityPrize.SubmissionBinaryLower.Dot6470CubicRecoveryAlgebra
set_option Elab.async false
set_option maxHeartbeats 2000000
namespace ProximityPrize.SubmissionBinaryLower.BinaryQuadCore6470
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd B6401KerDOrders
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402QuotientSpace
open B6402DimensionBudget B6402LocalMoments B6402Moments
open P64Caps.Weighted P64LineOrder BCHKSSubstitutionVanish
open scoped BigOperators Classical
theorem quadratic_primary_data {K:Type} {I:Type*} [Field K] [CharP K 2]
 [Fintype I] [DecidableEq I] {w WF W s q H T:ℕ}
 (hw:0<w) (hs:2≤s) (hH:H≤T)
 (m k:I→ℕ) (x:I→K) (y:I→Polynomial K) (hy:∀i,(y i).natDegree≤q)
 (F:ContactPoly (Polynomial K)) (fc:KerDIdx w WF 2→Polynomial K)
 (eqF:F=∑ e,cC (fc e)*kerDBasisPoly e.1)
 (Fz:mixed q F≤H) (slope:F.natDegree=2) (irr:Irreducible F)
 (inv:contactDeriv F=0) (lifted:Irreducible (liftCRat F))
 (ord:∀i,twOrdGE (localized (x i) (y i) fc) (k i))
 (exactOrd:∀i,∃a b,a+b=k i∧twCoeff (localized (x i) (y i) fc) a b≠0)
 (surplus:(∑i,Fintype.card (Seeds (m i) s q T))+
   Fintype.card (Slots w (W-wdeg w F) (s-F.natDegree) q (T-mixed q F))<
   Fintype.card (Slots w W s q T)+
   ∑i,Fintype.card (Seeds (m i-k i) (s-2) q (T-H))):
 ∃ (G:ContactPoly (Polynomial K)) (Q:BiPoly (Polynomial K))
   (gc:KerDIdx w W s→Polynomial K)
   (vc:(i:I)→LocalBasisIdx (m i-k i) (s-2)→Polynomial K),
    G=∑ e,cC (gc e)*kerDBasisPoly e.1 ∧ Q=resultant F G 2 s ∧
    Q≠0 ∧ G.natDegree≤s ∧ wdeg w G≤W ∧ mixed q G≤T ∧
    (∀i,twOrdGE (localized (x i) (y i) gc-localized (x i) (y i) fc*
      multiplier (vc i)) (m i)):=by
 classical
 let extra:((Global K w W s q T×Aux K m k s 2 q T H)×(Fin 0→K))→ₗ[K](Fin 0→K):=0
 have unique:∀ z,extra ((0,0),z) = 0 → z = 0:=by
  intro z _
  exact Subsingleton.elim _ _
 have surplus':(∑i,Fintype.card (Seeds (m i) s q T))+Fintype.card (Fin 0)+
   Fintype.card (Slots w (W-wdeg w F) (s-F.natDegree) q (T-mixed q F))<
   Fintype.card (Slots w W s q T)+
   (∑i,Fintype.card (Seeds (m i-k i) (s-2) q (T-H)))+Fintype.card (Fin 0):=by
  simpa using surplus
 obtain ⟨u,v,z,_,proper,pg,_,Gs,Gw,Gz⟩:=
  B6402CombinedInterpolation.interpolate hw hs hH m k x y hy fc F eqF Fz
   irr (by omega) inv lifted ord exactOrd extra unique surplus'
 let G:=source q T u
 let Q:=resultant F G 2 s
 have hQ:Q≠0:=by simpa only[Q,G,slope] using proper
 exact ⟨G,Q,decode (width q T) u,(fun i=>decode (localWidth q (T-H)) (v i)),
  rfl,rfl,hQ,Gs,Gw,Gz,pg⟩

theorem quadratic_family_roots
 {K:Type} {I:Type*} [Field K] [CharP K 2] [Fintype I] [DecidableEq I]
 {w WF W s:ℕ} (hw:0<w)
 (x:I↪K) (y:I→Polynomial K) (m k:I→ℕ)
 (F G:ContactPoly (Polynomial K)) (Q:BiPoly (Polynomial K))
 (fc:KerDIdx w WF 2→Polynomial K) (gc:KerDIdx w W s→Polynomial K)
 (vc:(i:I)→LocalBasisIdx (m i-k i) (s-2)→Polynomial K)
 (eqF:F=∑ e,cC (fc e)*kerDBasisPoly e.1)
 (eqG:G=∑ e,cC (gc e)*kerDBasisPoly e.1)
 (eqQ:Q=resultant F G 2 s)
 (hFd:F.natDegree≤2) (hGd:G.natDegree≤s) (Gw:wdeg w G≤W)
 (primaryGood:∀ i,twOrdGE
   (localized (x i) (y i) gc-localized (x i) (y i) fc*multiplier (vc i)) (m i)):
 ∀ (z:K) (P:Polynomial K) (A:Finset I),P.natDegree≤w →
  evalContact (evalZContact F z) P=0 →
  (∀i∈A,P.eval (x i)=(y i).eval z) →
  W<∑ i∈A,2*m i → triEval Q z P=0:=by
 classical
 intro z P A pd onF agree load
 let n (i:I):ℕ:=if i∈A then 2*m i else 0
 have onFC:evalContact (evalZContact (∑ e,cC (fc e)*kerDBasisPoly e.1) z) P=0:=by
  rw[←eqF]
  exact onF
 have pow (i:I):(Polynomial.X-C (x i))^(n i)∣evalContact (evalZContact G z) P:=by
  by_cases h:i∈A
  ·simp only[n,if_pos h]
   rw[eqG]
   exact B6402WitnessRootLoad.fitted (x i) (y i) z P fc gc (multiplier (vc i))
    (m i) (primaryGood i) onFC (agree i h)
  ·simp only[n,if_neg h,pow_zero,one_dvd]
 have dg:=natDegree_evalContact_le w W (by omega) (evalZContact G z) P pd
  (B6402WitnessRootLoad.specialize_degree w W G Gw z)
 have hn:(∑ i:I,n i)=∑ i∈A,2*m i:=by
  change (∑ i:I,if i∈A then 2*m i else 0)=∑ i∈A,2*m i
  simp only[←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
 have load':W<∑ i:I,n i:=by rwa[hn]
 have vanish:=B6407MixedRegular.zero_of_root_orders x _ n pow (dg.trans_lt load')
 rw[eqQ]
 exact triEval_resultant_eq_zero F G 2 s hFd hGd (by omega) z P onF vanish

theorem quadratic_resultant_spatial_of_eq {K:Type} [Field K] [CharP K 2]
 (F G:ContactPoly (Polynomial K)) (Q:BiPoly (Polynomial K))
 (w WF W s:ℕ) (eqQ:Q=resultant F G 2 s)
 (hF:wdeg w F≤WF) (hG:wdeg w G≤W) (lo:2*(w-1)≤WF):
 weightedSupportDegree Q w≤2*W+s*(WF-2*(w-1)):=by
 rw[eqQ]
 exact weightedSupportDegree_resultant_le F G w WF W 2 s hF hG lo

theorem slots_card_mono {w W W' s q T T':ℕ} (hw:0<w)
 (hW:W≤W') (hT:T≤T'):
 Fintype.card (Slots w W s q T)≤Fintype.card (Slots w W' s q T'):=by
 classical
 let incl (e:KerDIdx w W s):KerDIdx w W' s:=⟨e.val,by
  rcases e with ⟨⟨k,r,b,a⟩,he⟩
  obtain ⟨hr,hs,hp⟩:=(mem_kerDIdxFinset_iff w W s hw k r b a).mp he
  exact (mem_kerDIdxFinset_iff w W' s hw k r b a).mpr ⟨hr,hs,hp.trans hW⟩⟩
 let lift (a:Slots w W s q T):Slots w W' s q T':=
  ⟨incl a.1,⟨a.2.val,by
    change a.2.val<T'+1-q*grade a.1.val
    exact a.2.isLt.trans_le (Nat.sub_le_sub_right (Nat.add_le_add_right hT 1) _)⟩⟩
 apply Fintype.card_le_of_injective lift
 intro ⟨a,i⟩ ⟨b,j⟩ he
 have hab:a=b:=Subtype.ext (congrArg (fun z:Slots w W' s q T'=>z.1.val) he)
 subst b
 have hij:i=j:=Fin.ext (congrArg (fun z:Slots w W' s q T'=>z.2.val) he)
 subst j
 rfl

end ProximityPrize.SubmissionBinaryLower.BinaryQuadCore6470
