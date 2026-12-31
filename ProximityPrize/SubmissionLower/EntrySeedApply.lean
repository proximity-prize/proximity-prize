import ProximityPrize.SubmissionLower.EntrySeedGrid
import ProximityPrize.SubmissionLower.EntryPairReject

set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3500000
set_option maxRecDepth 23000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Contact.MidSeed
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][CharP k 2130706433][CharP E 2130706433][Infinite E]
 {fam:Family}{ρ:K →+* k}{T:Finset K}{R H F:Form k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
structure Residual(ρ₀:K →+* k) (fam₀:Family) (E₀:Type) [Field E₀]
  [Algebra (Polynomial k) E₀](H F:Form k)(A U:ℕ):Prop where
 nonzero:F≠0
 degree:F.totalDegree≤A
 width:Raw.index F≤U
 height:altitude 132125 (H*F)<217*178305
 hits:∀z∈fam₀.labels,eval (fieldJet E₀ ρ₀ fam₀ z)
  (MvPolynomial.map (algebraMap (Polynomial k) E₀) (H*F))=0

theorem Residual.on_complement{A U:ℕ}(s:Residual ρ fam E H F A U)
  {z:K}(hz:z∈fam.labels)(hh:eval (jets z) (toE H)≠0):
  eval (jets z) (toE F)=0:=by
 have ht:=s.hits z hz
 rw[map_mul,map_mul,mul_eq_zero] at ht
 exact ht.resolve_left hh

private theorem one_box:(1:Form k)∈box k 0 0 0:=
 full_box.mpr ⟨by simp,by simp[Raw.index,weightedTotalDegree,support_one,Finsupp.weight_apply]⟩

private theorem one_altitude:altitude 132125 (1:Form k)≤0*178305:=by
 simp[Raw.altitude,weightedTotalDegree,support_one,Finsupp.weight_apply]

theorem assemble{A U M r:ℕ}{μ:I→ℕ}(fit:Fits fam 132125)
  (hH₀:H≠0)(hr:0<r)(hM:M*178305≤217*178305+(r-1)*altitude 132125 H)
  (hμ:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hF:F∈physical k A U U 132125 (M*178305-r*altitude 132125 H))
  (hF₀:F≠0)
  (hcontact:∀i,lineX (grid ρ i)^(M-r*μ i)∣tube (grid ρ i) (word ρ fam i) F):
  Residual ρ fam E H F A U:=by
 obtain⟨x,hx⟩:=support_nonempty.mpr hF₀
 have hpos:=(Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
 obtain⟨hbox,halt⟩:=(physical_iff hpos).mp hF
 obtain⟨hb,hu⟩:=full_box.mp hbox
 have hpow (j:ℕ):altitude 132125 (H^j*F)=j*altitude 132125 H+altitude 132125 F:=by
  induction j with
  | zero=>simp
  | succ j ih=>
   rw[pow_succ',mul_assoc,altitude_mul hH₀ (mul_ne_zero (pow_ne_zero _ hH₀) hF₀),
    ih,Nat.succ_mul]
   omega
 have hshift:(r-1)*altitude 132125 H+altitude 132125 H=r*altitude 132125 H:=by
  have he:r-1+1=r:=by omega
  calc
   _=(r-1+1)*altitude 132125 H:=by rw[Nat.add_mul,one_mul]
   _=_:=by rw[he]
 have hf:altitude 132125 (H^r*F)<M*178305:=by
  rw[hpow]
  omega
 have hf':altitude 132125 (H*F)<217*178305:=by
  rw[altitude_mul hH₀ hF₀]
  omega
 have had:accepts (grid ρ) (word ρ fam) M (H^r*F):=by
  intro i
  rw[map_mul,map_pow]
  refine(pow_dvd_pow _ (show M≤μ i*r+(M-r*μ i) by rw[mul_comm (μ i)];omega)).trans ?_
  rw[pow_add,pow_mul]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd (hμ i).divides r) (hcontact i)
 refine⟨hF₀,hb,hu,hf',fun z hz=> ?_⟩
 have hv:eval (jets z) (toE (H^r*F))=0:=by
  rw[←aeval_eq_eval,←thick_one]
  exact sample_order (j:=0) (g:=46180) hz (fit z hz) (by decide)
   (by rw[mul_zero,add_zero];exact hf) had
 rw[map_mul,map_pow,eval_mul,eval_pow] at hv
 rw[map_mul,eval_mul]
 rcases mul_eq_zero.mp hv with he|he
 · rw[eq_zero_of_pow_eq_zero he,zero_mul]
 · rw[he,mul_zero]

theorem Plan.seed{A U n:ℕ}(plan:Plan H.totalDegree (Raw.index H) n A U)
  (hA:Atom R H)(h:Full fam jets (toE H) H.totalDegree (Raw.index H) T)
  (g:MidConcrete k fam jets)(hH:PolyBox k 1100000000 (toE H))
  (fit:Fits fam 132125)(hn:n≤T.card):
  ∃F:Form k,Residual ρ fam E H F A U:=by
 by_cases ht:(H.totalDegree+Raw.index H)*178305≤altitude 132125 H
 · exfalso
   exact(not_lt_of_ge (Nat.cast_le.mpr hn:(n:ℚ)≤T.card))
    ((MidPair.tall_cost hA h g fit ht).trans_lt plan.tall.basic)
 have hH₀:=hA.prime.ne_zero
 have htop:=le_of_lt (lt_of_not_ge ht)
 obtain⟨a,w,m,e,M,r,p,q,δ,y,hr,hM,hm,hg,hprice⟩:=
  plan.care _ (altitude_degree _ hH₀) htop
 choose μ hμ using fun i=>precision_exists hA (grid ρ i) (word ρ fam i)
 rcases hm.cover hA hμ IRSProfile.card_index hg with
  ⟨F,hF,hout,hcong⟩ | ⟨F,hF,hF₀,hcontact⟩
 · exfalso
   have hf:F≠0:=fun he=>hout (he ▸ dvd_zero H)
   obtain⟨x,hx⟩:=support_nonempty.mpr hf
   have hpos:=(Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
   obtain⟨hbox,halt⟩:=(physical_iff hpos).mp hF
   have hP:¬ toE H∣toE (1:Form k):=by simpa using h.prime.not_dvd_one
   apply hout
   refine MidPair.force_with_mask hA h g hH hn hf hbox
    (halt.le.trans (Nat.sub_le ..)) one_ne_zero one_box one_altitude hP htop
    (by simpa using hprice) ?_
   intro z hz _ hd
   have hz':=h.inside hz
   obtain⟨s,hc,hs⟩:=chosen ρ fam hz'
   apply read_zero.mpr
   rw[pderiv_map] at hd
   exact regular_vanish (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (fit z hz'))
    hs hc hμ hcong (read_zero.mp (h.vanishes z hz)) (mt read_zero.mpr hd) halt
 · exact⟨F,assemble fit hH₀ hr hM hμ hF hF₀ hcontact⟩

end Aster71.Contact.MidSeed
end
