import ProximityPrize.SubmissionLower.EntrySeedApply
import ProximityPrize.SubmissionLower.EntryNarrowClaim
import ProximityPrize.SubmissionLower.EntryAccess
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Contact.MidSeed
open MvPolynomial Finset Koala73.Geometry Koala73.Loom ProximityPrize.Benchmark
open Koala73.Protocol Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][CharP E 2130706433][Infinite E]
 {fam:Family}{ρ:K →+* k}{H F D:Form k}{A U:ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000
theorem Residual.more(s:Residual ρ fam E H F A U)(g:MidConcrete k fam jets)
  (hH₀:H≠0)(hDH:H∣D)(hD:D∣H*F)(W:Trial)
  (hl:A-(D.totalDegree-H.totalDegree)+W.price (U-(Raw.index D-Raw.index H)) <
   (Raw.rest fam jets D).card):
  ∃G,G∣F∧Excess fam jets (H*F) D G W:=by
 obtain⟨Q,rfl⟩:=hDH
 obtain⟨J,hJ⟩:=hD
 have hF:F=Q*J:=mul_left_cancel₀ hH₀ (by simpa only[mul_assoc] using hJ)
 have hQ₀:Q≠0:=left_ne_zero_of_mul (hF ▸ s.nonzero)
 have hJ₀:J≠0:=right_ne_zero_of_mul (hF ▸ s.nonzero)
 have hd:=s.degree
 rw[hF,totalDegree_mul_of_isDomain hQ₀ hJ₀] at hd
 have hu:=s.width
 rw[hF,index_mul hQ₀ hJ₀] at hu
 rw[totalDegree_mul_of_isDomain hH₀ hQ₀,index_mul hH₀ hQ₀] at hl
 have hmass:J.totalDegree≤A-((H.totalDegree+Q.totalDegree)-H.totalDegree):=by omega
 have hw:Raw.index J≤U-((Raw.index H+Raw.index Q)-Raw.index H):=by omega
 have hx:locus jets (Raw.rest fam jets (H*Q)) J=Raw.rest fam jets (H*Q):=by
  refine filter_true_of_mem fun z hz=> ?_
  obtain⟨hz,hq⟩:=mem_filter.mp hz
  have hf:=s.hits z hz
  rw[hJ,map_mul,map_mul] at hf
  exact(mul_eq_zero.mp hf).resolve_left hq
 by_contra! none
 have hg:∀G,Atom J G →
   (locus jets (Raw.rest fam jets (H*Q)) G).card≤W.price (Raw.index G):=by
  intro G atom
  apply le_of_not_gt
  intro large
  have hgf:G∣F:=by
   rw[hF]
   exact atom.divides.trans (dvd_mul_left ..)
  have hgd:(H*Q)*G∣H*F:=by
   rw[hJ]
   exact mul_dvd_mul_left _ atom.divides
  exact none G hgf ⟨⟨atom.prime,hgf.trans (dvd_mul_left ..),atom.positive⟩,hgd,large⟩
 have hb:=Raw.spread (T:=Raw.rest fam jets (H*Q)) W hJ₀
  (g.jets.values.mono (filter_subset _ _)) hg
 rw[hx] at hb
 exact hl.not_ge (hb.trans (Nat.add_le_add hmass (W.price_mono hw)))

end Aster71.Contact.MidSeed
end
noncomputable section
namespace Aster71.Contact.Entry
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H G D:Form k}{b u n m c p q r t A U l d:ℕ}{f:Family}{T:Finset K}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
open Aster71.Tests JointSeed.Ordinary
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
def mixture(p q b u:ℕ):ℕ:=b+(p*b+q*u)*1000000000000

theorem mixture_mono(hb:b≤A)(hu:u≤U):mixture p q b u≤ mixture p q A U:=by
 unfold mixture
 gcongr

private theorem mixed_spread {y:K→ Coord→E} (hn:F≠0)
  (hj:Set.InjOn (fun z => y z 0) (T:Set K))
  (h : ∀ H,Atom F H→(locus y T H).card≤ mixture p q H.totalDegree (Raw.index H)) :
  (locus y T F).card≤ mixture p q F.totalDegree (Raw.index F):=by
 induction F using UniqueFactorizationMonoid.induction_on_prime with
 | h₁ => exact False.elim (hn rfl)
 | h₂ F hF => simp [locus_unit hF]
 | h₃ F H hF hp ih =>
  have h₀:(locus y T H).card≤ mixture p q H.totalDegree (Raw.index H):=by
   rcases Nat.eq_zero_or_pos (Raw.index H) with he|he
   · exact (locus_zero hp he hj).trans (Nat.le_add_right ..)
   exact h H ⟨hp,dvd_mul_right ..,he⟩
  have h₁:=ih hF (fun G hG =>
   h G ⟨hG.prime,hG.divides.trans (dvd_mul_left ..),hG.positive⟩)
  rw [locus_mul,totalDegree_mul_of_isDomain hp.ne_zero hF,index_mul hp.ne_zero hF]
  refine (card_union_le ..).trans ((Nat.add_le_add h₀ h₁).trans_eq ?_)
  unfold mixture
  ring

structure Selected(k:Type) [Field k] [Algebra (Polynomial k) E]
  (f:Family)(y:K→ Coord→E)(T:Finset K)(G H:Form k)
  (A U p q:ℕ):Prop extends Atom G H where
 inc:Incidence f y (MvPolynomial.map (algebraMap (Polynomial k) E) H)
  H.totalDegree (Raw.index H) (locus y T H)
 degree:H.totalDegree≤A
 weight:Raw.index H≤U
 box:PolyBox k 1100000000 (MvPolynomial.map (algebraMap (Polynomial k) E) H)
 pay:mixture p q H.totalDegree (Raw.index H)<(locus y T H).card
 access:3∈(MvPolynomial.map (algebraMap (Polynomial k) E) H).vars →
  Accessible (Ideal.span {MvPolynomial.map (algebraMap (Polynomial k) E) H})

/-- Independently charge degree and index. Descent is needed only for an active
    equation that is reducible over the separable closure. -/
theorem mixed_select(g:MidConcrete k f jets)(hT:T⊆f.labels)(h₀:F≠0)
  (hb:F.totalDegree≤A)(hw:Raw.index F≤U)(hA:A≤292)
  (hh:altitude d F≤1100000000)
  (hpay:mixture p q A U<(locus jets T F).card):
  ∃G H:Form k,Selected k f jets T G H A U p q:=by
 have aux:∀i:ℕ, ∀F:Form k,F≠0→F.totalDegree≤A→Raw.index F≤ i →
   i≤U→altitude 0 F≤1100000000 →
   mixture p q F.totalDegree (Raw.index F)<(locus jets T F).card →
   ∃G H:Form k,Selected k f jets T G H A U p q:=by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih=>
   intro R hn hdeg hw hi hh hm
   by_contra none
   refine hm.not_ge (mixed_spread hn (g.jets.values.mono hT) ?_)
   intro H a
   by_contra! h
   have hb':=(degree_factor hn a.divides).trans hdeg
   have hw':=(index_factor hn a.divides).trans hw
   have hx:PolyBox k 1100000000 (toE H):=
    polyBox_map (altitude_iff.mp ((altitude_factors _ hn a.divides).trans hh))
   have ht:Incidence f jets (toE H) H.totalDegree (Raw.index H) (locus jets T H):=
    ⟨a.typeCap,(filter_subset _ _).trans hT,card_pos.mp ((Nat.zero_le _).trans_lt h),
     fun z hz=>(mem_filter.mp hz).2⟩
   apply none
   refine⟨R,H,a,ht,hb',hw'.trans hi,hx,h,?_⟩
   intro ha
   by_contra hna
   obtain⟨J,hJ,hbJ,huJ,hJ₀,hvan⟩:=trace_down ht.toTypeCap (hb'.trans hA) ha hx hna
   have hp:=a.positive
   have hsub:locus jets T H⊆locus jets T J:=
    fun z hz=>mem_filter.mpr ⟨(mem_filter.mp hz).1,hvan _ (mem_filter.mp hz).2⟩
   exact none (ih (Raw.index J) (by omega) J hJ (by omega) le_rfl (by omega) hJ₀
    ((mixture_mono (by omega) (by omega)).trans_lt (h.trans_le (card_le_card hsub))))
 exact aux U F h₀ hb hw le_rfl ((altitude_mono (Nat.zero_le _) _).trans hh)
  ((mixture_mono hb hw).trans_lt hpay)

theorem _root_.Aster71.Contact.MidSeed.Residual.selected
  (s:MidSeed.Residual ρ f E D F A U)(g:MidConcrete k f jets)
  (hD:D≠0)(hA:A≤292)
  (hpay:(hits f jets D).card+mixture p q A U<f.labels.card):
  ∃G H:Form k,Selected k f jets (Raw.rest f jets D) G H A U p q:=by
 have h₀:=s.nonzero
 have hheight:=s.height
 rw[altitude_mul hD h₀] at hheight
 refine mixed_select g (filter_subset _ _) h₀ s.degree s.width hA
  (show altitude 132125 F≤1100000000 by omega) ?_
 have eq:locus jets (Raw.rest f jets D) F=Raw.rest f jets D:=
  filter_true_of_mem (fun z hz=>s.on_complement (mem_filter.mp hz).1 (mem_filter.mp hz).2)
 rw[eq]
 have:=sum_rest f jets D
 omega

def NarrowDual(b u r t n m:ℕ):Prop:=
 ∃l σ σ',l≤b∧PortCost 1 b u 0 0 n σ∧ExtPortCost0 r t l u m σ'∧σ+σ'≤ midLongSum


end Aster71.Contact.Entry
end
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
noncomputable section
namespace Aster71.Contact.Entry
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H G D:Form k}{b u n m c p q r t A U l d:ℕ}{f:Family}{T:Finset K}
 {R:MvPolynomial Coord E}{σ σ₀ σ₁:ℚ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
open Aster71.Tests JointSeed.Ordinary
def Bundle{f:Family}{y:K→ Coord→E}(g:MidConcrete k f y)
  (D:Form k)(σ:ℚ):Prop:=
 ∃(S:Finset (Form k)) (L:Form k→ℕ),D= ∏H∈S,H ∧
  (∀H∈S,TypeCap (toE H) H.totalDegree (Raw.index H)) ∧
  (∀H∈S, ∀G∈S,H≠G→IsRelPrime (toE H) (toE G)) ∧
  (∀H∈S,0<L H)∧(∀H∈S,L H≤H.totalDegree) ∧
  (↑(∑H∈S,g.supply.matched (toE H) 1 0 (L H)):ℚ)≤σ

variable{g:MidConcrete k f (fieldJet E ρ f)}

theorem Bundle.empty:Bundle (k:=k) (E:=E) g 1 0:=by
 exact⟨∅,fun _=>0,by simp⟩

theorem Bundle.nonzero(w:Bundle (k:=k) (E:=E) g D σ):D≠0:=by
 obtain⟨S,L,rfl,ht,_⟩:=w
 exact Finset.prod_ne_zero_iff.mpr fun H hH=>fun he=>
  (ht H hH).prime.ne_zero (by rw[he,map_zero])

theorem Bundle.append(w:Bundle (k:=k) (E:=E) g D σ)
  (p:ReadyFactor k f jets (toE H) H.totalDegree (Raw.index H) T)
  (hD:∀x∈T,eval (jets x) (toE D)≠0)
  (hn:0<n)(hh:n≤T.card)(hc:ExtPortCost H.totalDegree (Raw.index H) 0 0 n σ₀):
  Bundle (k:=k) (E:=E) g (D*H) (σ+σ₀):=by
 obtain⟨S,L,rfl,ht,ho,hl,hu,hw⟩:=w
 have hco:∀G∈S,IsRelPrime (toE G) (toE H):=by
  intro G hG
  exact(p.incidence.coprime hD).of_dvd_left (map_dvd toE (Finset.dvd_prod_of_mem id hG))
 have hnew:H∉S:=fun hm=>
  p.incidence.prime.not_unit ((hco H hm).isUnit_of_dvd (dvd_refl _))
 obtain⟨M,hM,hb,hm⟩:=p.bill g
  (show DoubleCap (1:MvPolynomial Coord E) 0 0 from ⟨one_ne_zero,Nat.zero_le _,Nat.zero_le _⟩)
  (by simp) hn hh hc.convert
 have hcost:(g.supply.matched (toE H) 1 0 M:ℚ)≤σ₀:=by linarith only[hm]
 let L' (G:Form k):=if G=H then M else L G
 have hL:∀G∈S,L' G=L G:=fun G hg=>
  if_neg fun eq:G=H=>hnew (eq ▸ hg)
 refine⟨insert H S,L',by rw[prod_insert hnew,mul_comm],?_,?_,?_,?_,?_⟩
 · intro G hg
   rcases mem_insert.mp hg with he|hG
   · subst G;exact p.incidence.toTypeCap
   exact ht G hG
 · intro G hg J hj hne
   rcases mem_insert.mp hg with he|hG
   · subst G
     exact(hco _ ((mem_insert.mp hj).resolve_left (Ne.symm hne))).symm
   rcases mem_insert.mp hj with he|hJ
   · subst J;exact hco _ hG
   exact ho _ hG _ hJ hne
 · intro G hg
   rcases mem_insert.mp hg with he|hG
   · subst G;simpa[L'] using hM
   rw[hL _ hG];exact hl _ hG
 · intro G hg
   rcases mem_insert.mp hg with he|hG
   · subst G;simpa[L'] using hb
   rw[hL _ hG];exact hu _ hG
 rw[sum_insert hnew,show L' H=M from if_pos rfl,Nat.cast_add]
 have heq:(∑G∈S,g.supply.matched (toE G) 1 0 (L' G)) =
   ∑G∈S,g.supply.matched (toE G) 1 0 (L G):=
  sum_congr rfl (fun G hg=>by rw[hL _ hg])
 rw[heq,add_comm]
 exact add_le_add hw hcost

theorem Bundle.deny(w:Bundle (k:=k) (E:=E) g D σ)
  (p:ReadyFactor k f jets R b u T)
  (hr:r≤D.totalDegree)(ht:t≤Raw.index D)
  (hD:∀x∈T,eval (jets x) (toE D)≠0)
  (hn:0<n)(hh:n≤T.card)(hc:ExtPortCost0 b u r t n σ₀)
  (hprice:σ+σ₀≤ midLongSum):False:=by
 have hd:DoubleCap (toE D) r t:=by
  refine⟨(map_ne_zero_iff _ (MvPolynomial.map_injective _ (IsFractionRing.injective ..))).mpr w.nonzero,?_,?_⟩
  · rw[base_degree];exact hr
  · rw[base_index];exact ht
 obtain⟨M,hM,hb,hm⟩:=p.bill g hd hD hn hh hc.convert
 obtain⟨S,L,he,ht,ho,hl,hu,hw⟩:=w
 have he':toE D= ∏H∈S,toE H:=by rw[he,map_prod]
 let h:=g.supply
 have ha:(∑j∈range 144500,finrank E (h.spaces j)) ≤
   occupancy 144500 63000 b u r t 0 144500 +
   h.matched R (toE D) r M + ∑H∈S,h.matched (toE H) 1 0 (L H):=by
  unfold occupancy Supply.matched
  rw[sum_comm (s:=S),←sum_add_distrib,←sum_add_distrib]
  exact sum_le_sum fun j hj=>(h.proper j (mem_range.mp hj)).rank_cluster
   hd p.incidence.toTypeCap hM hb he' ht ho hl hu
 have hh':=h.lower.trans (Nat.cast_le (α:=ℚ) |>.mpr ha)
 rw[Nat.cast_add,Nat.cast_add] at hh'
 exact(hh'.trans_lt (add_lt_add_of_lt_of_le hm hw)).not_ge
  ((add_comm _ _).le.trans hprice)

theorem _root_.Aster71.Contact.MidSeed.Residual.after
  (s:MidSeed.Residual ρ f E H F A U)(hd:H∣D)
  (g:MidConcrete k f jets)(hh:H≠0)(hA:A≤292)
  (hpay:(hits f jets D).card+mixture p q A U<f.labels.card):
  ∃G J:Form k,Selected k f jets (Raw.rest f jets D) G J A U p q:=by
 have h₀:=s.nonzero
 have hheight:=s.height
 rw[altitude_mul hh h₀] at hheight
 refine mixed_select g (filter_subset _ _) h₀ s.degree s.width hA
  (show altitude 132125 F≤1100000000 by omega) ?_
 have eq:locus jets (Raw.rest f jets D) F=Raw.rest f jets D:=by
  refine filter_true_of_mem fun z hz=> ?_
  obtain⟨hz,hm⟩:=mem_filter.mp hz
  refine s.on_complement hz ?_
  obtain⟨K,rfl⟩:=hd
  rw[map_mul,map_mul] at hm
  exact left_ne_zero_of_mul hm
 rw[eq]
 have:=sum_rest f jets D
 omega

end Aster71.Contact.Entry
end
