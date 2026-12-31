import ProximityPrize.SubmissionLower.EntryLowStock
import ProximityPrize.SubmissionLower.EntryAccess
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

noncomputable section
namespace Aster71.Contact.Entry
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers Aster71.Factors
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H:Form k}{b u m c:ℕ}{f:Family}{T:Finset K}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
variable{G J:Form k}
private theorem strip_traced(g:MidConcrete k f jets)
  (hn:G≠0)(hb:G.totalDegree≤146)(hu:Raw.index G≤64)
  (hh:altitude 0 G≤1100000000)(a:Atom G J)
  (hi:2069*Raw.index J*1000000000000<(hits f jets J).card):
  Leading ρ f E G J 2069:=by
 have deg:=(degree_factor hn a.divides).trans hb
 have wt:=(index_factor hn a.divides).trans hu
 have ic:Incidence f jets (toE J) J.totalDegree (Raw.index J) (hits f jets J):=
  ⟨a.typeCap,filter_subset _ _,card_pos.mp ((Nat.zero_le _).trans_lt hi),
   fun _ hz=>(mem_filter.mp hz).2⟩
 have box:PolyBox k 1100000000 (toE J):=
  polyBox_map (altitude_iff.mp ((altitude_factors _ hn a.divides).trans hh))
 refine⟨a,ic,by omega,by omega,box,?_,box.mid_short le_rfl (ic.degree.le.trans (by omega)),hi⟩
 by_contra hs
 have bound:=ic.mid_projected g box le_rfl a.positive hs
  (show J.totalDegree≤292 by omega) (by decide) (by omega)
 exact hi.not_ge ((Nat.cast_le (α:=ℚ)).mp
  (bound.trans (early_projected (by omega) (by decide))))

private theorem slice_reduced(hb:b≤59)(hu:3≤u)(hw:u≤18):
  mid_slice b u 146 64≤2069*(u:ℚ)*1000000000000:=by
 have ht:mid_slice 59 u 146 64≤2069*(u:ℚ)*1000000000000:=by
  interval_cases u<;>decide+kernel
 have hr:(originRate b u:ℚ)≤originRate 59 u:=by
  apply Nat.cast_le.mpr
  unfold originRate
  gcongr
 refine le_trans ?_ ht
 unfold mid_slice costM
 dsimp only
 gcongr

theorem Leading.strip_cross(a:Leading ρ f E F H c)
  (hn:¬ Accessible (Ideal.span {toE H}))
  (g:MidConcrete k f jets)(h:Full f jets (toE J) J.totalDegree (Raw.index J) T)
  (hb:2*J.totalDegree≤H.totalDegree)(hu:Raw.index J≤18)(htot:J.totalDegree≤59)
  (ht:T⊆hits f jets H):
  T.card≤2069*Raw.index J*1000000000000:=by
 let L:=SeparableClosure E
 let _:Infinite L:=Infinite.of_injective (algebraMap E L) (algebraMap E L).injective
 let _:CharP L 2130706433:=charP_of_injective_ringHom (algebraMap E L).injective _
 let σ:=MvPolynomial.map (σ:=Coord) (algebraMap E L)
 have hdp:pderiv 3 (toE H)≠0:=active_partial (a.incidence.degree.le.trans_lt
  (a.degree.trans_lt (by decide:292<2130706433))) a.active
 have hn':¬ Prime (σ (toE H)):=
  fun hp=>hn (Accessible.of_map (L:=L) a.incidence.prime hp hdp)
 obtain⟨P,hp,hdiv⟩:=first_factor (L:=L) a.incidence.toTypeCap
 have hp':TypeCap P P.totalDegree (idx P):=⟨hp,rfl,rfl⟩
 obtain⟨hp₁,hp₂,_⟩:=paired a.incidence.toTypeCap hp' hdiv hn'
 obtain⟨Q,hq,hq'⟩:=first_factor (L:=L) h.toTypeCap
 have hdeg:Q.totalDegree≤J.totalDegree:=
  (totalDegree_le_of_dvd_of_isDomain hq'
   ((map_ne_zero_iff σ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr
    h.prime.ne_zero)).trans_eq ((mapped_degree ..).trans h.degree)

 have hidx:idx Q≤Raw.index J:=by
  obtain⟨R,he⟩:=hq'
  have he':=(mapped_index (algebraMap E L) (toE J)).trans h.index
  have hnQ:Q*R≠0:=he ▸
   (map_ne_zero_iff σ (MvPolynomial.map_injective _ (algebraMap E L).injective)).mpr h.prime.ne_zero
  rw[he,idx,weight_mul _ hq.ne_zero (right_ne_zero_of_mul hnQ),←idx,←idx] at he'
  omega
 have h₁:=a.degree
 have h₂:=a.weight
 have hj:Full f (extended L jets) Q Q.totalDegree (idx Q) T:=
  ⟨⟨⟨hq,rfl,rfl⟩,h.inside,h.nonempty,
    fun z hz=>through h.prime hq hq' (h.vanishes z hz)⟩,
   Factors.active h.prime hq hq' h.derivative,by omega⟩
 have hnot:¬ Q∣P:=by
  intro hd
  have hcom:=hq.associated_of_dvd hp hd
  have hm:=all_conjugates a.incidence.prime hp hdiv
   (Covers.base (hcom.dvd'.trans hq'))
  have hsub:=reflect_dvd hm
  have he:=(totalDegree_le_of_dvd_of_isDomain hsub h.prime.ne_zero)
  rw[h.degree,a.incidence.degree] at he
  have:=h.degree_pos
  omega
 obtain⟨D,hD⟩:=extend_jets L g.jets
 let g':MidSetup f (extended L jets):=
  ⟨g.basis,g.rate,g.rates,_,_,D,hD,long_lift L g.supply⟩
 have fee:=hj.mid_intersection g' (flat_mem.mpr
  ⟨show P.totalDegree≤146 by omega,show idx P≤64 by omega⟩) hnot
  (fun z hz=>through a.incidence.prime hp hdiv (a.incidence.vanishes _ (ht hz)))
 have hs:=fee.trans (slice_reduced (by omega) hj.low (by omega))
 have hs':T.card≤2069*idx Q*1000000000000:=by exact_mod_cast hs
 exact hs'.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hidx))


/-- Every over-budget geometric factor is accessible. The small trace equation
covers all of its samples and the original split factor bounds each intersection. -/
theorem Leading.strip_access(a:Leading ρ f E F H c)
  (g:MidConcrete k f jets)(fit:Aster71.Contact.Fits f 132125)(hc₀:1035≤c):
  Accessible (Ideal.span {toE H}):=by
 by_contra hn
 obtain⟨G,hG,hb,hu,ht,hs⟩:=a.compress hn
 let T:=hits f jets H
 let W:Trial:=⟨2069,0,0,0,[]⟩
 have sub:T⊆f.labels:=a.incidence.inside
 have hs':locus jets T G=T:=filter_true_of_mem
  (fun z hz=>(mem_filter.mp (hs hz)).2)
 have hd:=a.degree
 have hw:=a.weight
 have hp:=a.positive
 have hpay:G.totalDegree+W.price (Raw.index G)<(locus jets T G).card:=by
  rw[hs']
  have hc:1035*Raw.index H*1000000000000<(hits f jets H).card:=
   lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc₀)) a.many
  unfold T W Trial.price
  dsimp
  omega
 refine hpay.not_ge (Raw.spread W hG (g.jets.values.mono sub) ?_)
 intro J hj
 change (locus jets T J).card≤2069*Raw.index J*1000000000000
 by_contra! high
 have hh:locus jets T J⊆hits f jets J:=fun z hz=>
  mem_filter.mpr ⟨sub (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩
 have hJ:=strip_traced g hG (by omega) (by omega) ht hj
  (high.trans_le (card_le_card hh))
 have hdJ:=degree_factor hG hj.divides
 have huJ:=index_factor hG hj.divides
 have hl:=hJ.low g fit (by decide) (by omega) (by omega)
 have hf:Full f jets (toE J) J.totalDegree (Raw.index J) (locus jets T J):=
  ⟨hJ.incidence.restrict hh (card_pos.mp ((Nat.zero_le _).trans_lt high)),hJ.active,by omega⟩
 have hh':=hJ.low2069 g le_rfl (by omega) hl
 have hdeg:J.totalDegree≤59:=by
  have h₀:=hf.low
  have hub:∀i:Fin 19,Aster71.Tests.prior2069Bound i.val≤59:=by decide+kernel
  exact hh'.trans (hub ⟨Raw.index J,by omega⟩)
 exact high.not_ge (a.strip_cross hn g hf (by omega) hl hdeg (filter_subset _ _))

end Aster71.Contact.Entry
end
