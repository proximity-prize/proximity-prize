import ProximityPrize.SubmissionLower.RevisedEdges
import ProximityPrize.SubmissionLower.RevisedGuide
import ProximityPrize.SubmissionLower.RevisedTotals
import ProximityPrize.SubmissionLower.RevisedPayment
import ProximityPrize.SubmissionLower.QuinticBooks3
import ProximityPrize.SubmissionLower.QuinticBooks2
import ProximityPrize.SubmissionLower.SparseRootGrid
import ProximityPrize.SubmissionLower.RootCountGrid
import ProximityPrize.SubmissionLower.PeakLedger7114
import ProximityPrize.SubmissionLower.PeakWindow7114
import ProximityPrize.SubmissionLower.RevisedEnrol
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
section
/- AtlasTrace71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:Layers μ}
variable{k l:ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable{p:Parameters}{c:Phase}{D₁:Catalog}
variable{ρ:Entry}
variable{tab:Layers (val p.mass)}
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{u:κ→Entry}{B₀:Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable{g:Decoders}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule K1_14.L Source2}
variable{J₁:Ideal R}{Γ':Finset K}{τ:ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable{J₀ I₀:Finset (Ideal R)}{f:Ideal R→Finset K}
variable{t₀:Ideal R→ℚ}
variable{O₀:Finset (Ideal R)}{owner:Ideal R→Ideal R}{bag:Ideal R→Finset K}
variable{Q:Motion}{u₀:Ideal R→Entry}{cost extra:ℚ}
variable{cut:K→Ideal R}{z₀:K}{Δ Λ:Finset K}{M₀:Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable{j₀:Fin 5}{S₀:Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Flow Ruling
open MvPolynomial (eval aeval mem_vars_iff_degreeOf_ne_zero degreeOf_le_iff)
variable{d₀ w₁ a₁ m:ℕ}{Q₁ Q₂:Raw}{q:ℚ}{I₁:Finset K}
section
def seedCap(a:ℕ):Fin 2→ℕ:= ![a,0]
structure Trace(g:Decoders) (w₀:K) (Γ:Finset K) (k d w a:ℕ) (q:ℚ) where
 e:(Fin 3 ⊕ Fin k) ≃ Fin (3+k)
 b:Fin k→ℕ
 pos:∀i,0<b i
 J:Ideal (MvPolynomial (Fin (3+k)) Ω)
 prime:J.IsPrime
 size:dim J=1
 x:K→Fin (3+k)→Ω
 inj:Set.InjOn x ↑Γ
 on:∀z∈Γ,x z∈MvPolynomial.zeroLocus Ω J
 bound:mixed J [boxSpace e Ω d w b]≤q
 lift:∀{n F},F∈tile slots d w (seedCap a) n →
  ∃f,f∈tile e d w b n∧ ∀z,eval (x z) f=eval (point g w₀ z) F
namespace Trace
variable(tr:Trace g w₀ Γ k d w₁ a₁ q)
include tr
theorem proper(hs:Γ'⊆Γ)(hF:Bound Q₁ d w₁ (seedCap a₁))
  (hz:∀z∈Γ',eval (physicalPoint g w₀ z) Q₁=0)
  (hv:∃z∈Γ,eval (physicalPoint g w₀ z) Q₁≠0):(Γ'.card:ℚ)≤q:=by
 have h:includeRaw Q₁∈tile slots d w₁ (seedCap a₁) 1:=by
  simpa[tile] using bound_raw.mp hF
 obtain⟨f,hf,he⟩:=tr.lift h
 have he' (z:K):aeval (tr.x z) f =
   algebraMap BaseField Ω (eval (physicalPoint g w₀ z) Q₁):=by
  rw[MvPolynomial.aeval_eq_eval,he,←MvPolynomial.aeval_eq_eval,raw_eval]
 have hn:f∉tr.J:=by
  intro hh
  obtain⟨z,hz',hv⟩:=hv
  have h₀:=tr.on z hz' f hh
  exact hv ((map_eq_zero_iff _ (algebraMap BaseField Ω).injective).mp ((he' z).symm.trans h₀))
 have hh:=Height.point_cut (u:=Γ'.attach) (z:=fun z=>tr.x z) tr.prime tr.size.le
  (box_good tr.e Ω d w₁ tr.b) hn (by simpa[tile] using hf)
  (fun i j h=>Subtype.ext (tr.inj (hs i.property) (hs j.property) h))
  (fun z _ a ha=>tr.on z (hs z.property) a ha)
  (fun z _=>by rw[he',hz _ z.property,map_zero])
 simpa using hh.trans tr.bound
end Trace
end

/- AtlasTracePrice71 -/
section
namespace Trace
variable(tr:Trace g w₀ Γ k d w₁ a₁ q)
include tr
theorem doubled{F:R}(hF:F∈tile slots (2*d) (2*w₁) (fun i=>2*seedCap a₁ i) n):
  ∃f,f∈tile tr.e (2*d) (2*w₁) (fun i=>2*tr.b i) n ∧
   ∀z,eval (tr.x z) f=eval (point g w₀ z) F:=by
 simp only[tile,←mul_assoc] at hF ⊢
 exact tr.lift (n:=n*2) hF
theorem regular(hw:1≤w₁)(hd:w₁≤d)(hm:w₁=2*m)
  (hs:Γ'⊆Γ)(pk:Ruling.Tuned.Agreement g w₀ Δ h)(hh:h≤5526)(hΓ:Γ⊆Δ)
  (hF:Bound Q₁ d w₁ (seedCap a₁))
  (hz:∀z∈Γ',eval (physicalPoint g w₀ z) Q₁=0)
  (hv:∀z∈Γ',eval (physicalPoint g w₀ z) (pderiv 2 Q₁)≠0):
  (Γ'.card:ℚ)≤263572*q:=by
 have hx:∀z∈Γ',aeval (point g w₀ z) (includeRaw Q₁)=0:=
  fun z h=>by rw[raw_eval,hz z h,map_zero]
 have hr:∀z∈Γ',eval (point g w₀ z) (includeRaw (implicitMotor Q₁).B)≠0:=by
  intro z h
  apply(implicit_sep _).mpr
  rw[includeRaw,MvPolynomial.pderiv_map]
  change aeval (point g w₀ z) (includeRaw (pderiv 2 Q₁))≠0
  rw[raw_eval,ne_eq,map_eq_zero_iff _ (algebraMap BaseField Ω).injective]
  exact hv z h
 have hc:=implicit_reads72 hx hr
 have hd':=implicit_speed hF hw hd
 obtain⟨A₀,hA,he⟩:=tr.doubled hd'.tile_B
 choose G₀ hg he' using fun i=>tr.doubled (hd'.tile_G i)
 have hu:Ruling.Tuned.Coverage tr.J tr.e (2*d) (2*w₁) (fun i=>2*tr.b i):=
  Ruling.Tuned.Coverage.of_coordinates hd'.positive (hd'.positive.trans hd'.range)
   (fun i=> .inl (Nat.mul_pos Dp (tr.pos i)))
 have h₁:(Γ'.card:ℚ)≤65893^1*mixed tr.J (List.replicate 1
   (tile tr.e (2*d) (2*w₁) (fun i=>2*tr.b i) 2)):=by
  refine hu.price hd'.range hA (fun i _=>hg i) pk hh (hs.trans hΓ) ?_ ?_
   (tr.inj.mono (Finset.coe_subset.mpr hs)) tr.prime le_rfl tr.size
   (fun z h=>tr.on z (hs h))
  · intro z h i hi
    rw[he,he']
    exact hc z h i hi
  intro z h
  rw[he];exact hr z h
 have h₂:tile tr.e (2*d) (2*w₁) (fun i=>2*tr.b i) 2 =
   boxSpace tr.e Ω d w₁ tr.b^4:=by
  subst w₁
  rw[tile,box_power_eq tr.e (by omega:2*m≤d)]
  simp only[←mul_assoc]
  rfl
 rw[List.replicate_one,h₂,mixed_pow (l:=[]) (by simp[ProperList]) tr.size.le (box_good ..)] at h₁
 norm_num at h₁
 linarith only[tr.bound,h₁]
end Trace
end

/- AtlasTraceGrant71 -/
section
def grantSize(d m a:ℕ):=(m+1)^2*(d-m+1)*(a+1)
def Grant(g:Decoders)(w₀:K)(Γ:Finset K)(d w a:ℕ)(H:Raw):Prop:=
 H≠0∧Bound H d w (seedCap a)∧ ∀z∈Γ,eval (physicalPoint g w₀ z) H=0
theorem obtain_grant(g:Decoders)(w₀:K)(hd:2*m≤d)
  (hc:Γ.card<grantSize d m a₁):
  ∃H:Raw,Grant g w₀ Γ d (2*m) a₁ H:=by
 let D₀:=boxSpace slots BaseField d (2*m) (seedCap a₁)
 let T₀:D₀ →ₗ[BaseField] (Γ→BaseField):=LinearMap.pi fun z=>
  (aeval (R:=BaseField) (physicalPoint g w₀ z)).toLinearMap.comp D₀.subtype
 have hm:=boxSpace_rank slots BaseField hd (seedCap a₁) 1
 rw[pow_one] at hm
 have he:Module.finrank BaseField D₀=grantSize d m a₁:=by
  simpa[seedCap,grantSize,Fin.prod_univ_two,D₀] using hm
 by_contra! hn
 have hi:Function.Injective T₀:=by
  apply(injective_iff_map_eq_zero T₀).mpr
  intro H hH
  apply Subtype.ext
  by_contra ht
  refine hn H ⟨ht,H.property,fun z hz=> ?_⟩
  rw[←MvPolynomial.aeval_eq_eval]
  exact congrFun hH ⟨z,hz⟩
 have h₁:=LinearMap.finrank_le_finrank_of_injective hi
 rw[he] at h₁
 simp only[Module.finrank_pi,Fintype.card_coe] at h₁
 omega
theorem Trace.grant(tr:Trace g w₀ Γ k d w₁ a₁ q)(hd:2*m≤d)(hw:2*m≤w₁)
  (hq:0≤q)(hn:q+1<grantSize d m a₁)(hc:q<Γ.card):
  ∃H:Raw,Grant g w₀ Γ d (2*m) a₁ H:=by
 have h₀: ⌊q⌋₊+1≤Γ.card:=Nat.succ_le_of_lt (Nat.floor_lt hq |>.mpr hc)
 have h₁: ⌊q⌋₊+1<grantSize d m a₁:=by
  exact_mod_cast (add_le_add_left (Nat.floor_le hq) (1:ℚ)).trans_lt hn
 obtain⟨δ,hδ,hδ'⟩:=Finset.exists_subset_card_eq h₀
 obtain⟨H,hH,hB,hz⟩:=obtain_grant g w₀ hd (Γ:=δ) (a₁:=a₁) (by omega)
 refine⟨H,hH,hB,?_⟩
 by_contra! he
 have hk:=tr.proper hδ (hB.mono_idx hw) hz he
 rw[hδ',Nat.cast_add,Nat.cast_one] at hk
 exact(Nat.lt_floor_add_one q).not_ge hk
theorem Grant.least(hG:∃H:Raw,Grant g w₀ Γ d w₁ a₁ H):
  ∃H:Raw,Grant g w₀ Γ d w₁ a₁ H ∧
   ∀F:Raw,Grant g w₀ Γ d w₁ a₁ F→H.totalDegree≤F.totalDegree:=by
 let Z₁:=fun n=> ∃H:Raw,Grant g w₀ Γ d w₁ a₁ H∧H.totalDegree=n
 have hex:∃n,Z₁ n:=by obtain⟨H,h⟩:=hG;exact⟨_,H,h,rfl⟩
 obtain⟨H,hH,hn⟩:=Nat.find_spec hex
 exact⟨H,hH,fun F hF=>hn.le.trans (Nat.find_min' hex ⟨F,hF,rfl⟩)⟩
end

/- AtlasTraceSeed71 -/
section
theorem Grant.seed_only(hG:Grant g w₀ Γ d w₁ a₁ Q₁)
  (h₀:degreeOf 0 Q₁=0)(h₁:degreeOf 1 Q₁=0)(h₂:degreeOf 2 Q₁=0):
  Γ.card≤a₁:=by
 have hb:Bound Q₁ 0 0 (seedCap a₁):=by
  apply bound_iff.mpr
  intro e he
  have hx:=degreeOf_le_iff.mp h₀.le _ he
  have hy:=degreeOf_le_iff.mp h₁.le _ he
  have hz:=degreeOf_le_iff.mp h₂.le _ he
  exact⟨by omega,by omega,(bound_iff.mp hG.2.1 e he).2.2⟩
 have he:includeRaw Q₁∈(varied Ω (MvPolynomial.X 3:R))^a₁:=by
  rw[←S_varied,S,seeds_pow]
  have hh:(fun i:Fin 2=>a₁*(![1,0] i))=seedCap a₁:=by
   funext i;fin_cases i<;>simp[seedCap]
  rw[hh]
  exact bound_raw.mp hb
 let π:=Polynomial.aeval (R:=Ω) (MvPolynomial.X 3:R)
 let W:=(Polynomial.degreeLE Ω a₁).map π.toLinearMap
 have hh:(varied Ω (MvPolynomial.X 3:R))^a₁≤W:=by
  apply Height.varied_le
  intro i hi
  exact⟨Polynomial.X^i,Polynomial.mem_degreeLE.mpr (by simpa using hi),Polynomial.aeval_X_pow _⟩
 obtain⟨f,hf,hf'⟩:=hh he
 change Polynomial.aeval (MvPolynomial.X 3:R) f=includeRaw Q₁ at hf'
 have hn:f≠0:=by
  intro h
  rw[h,map_zero] at hf'
  exact hG.1 (raw_injective (hf'.symm.trans (map_zero _).symm))
 have hc:Γ.image (fun z=>point g w₀ z 3)⊆f.roots.toFinset:=by
  intro y hy
  obtain⟨z,hz,rfl⟩:=mem_image.mp hy
  rw[Multiset.mem_toFinset,Polynomial.mem_roots hn,Polynomial.IsRoot]
  have hv:=congrArg (aeval (R:=Ω) (point g w₀ z)) hf'
  rw[←Polynomial.aeval_algHom_apply,MvPolynomial.aeval_X,raw_eval,hG.2.2 _ hz,map_zero] at hv
  simpa only[Polynomial.coe_aeval_eq_eval] using hv
 have hc':=Finset.card_le_card hc
 rw[Finset.card_image_of_injective _ (seed_injective g w₀)] at hc'
 exact hc'.trans ((Multiset.toFinset_card_le _).trans
  ((Polynomial.card_roots' _).trans (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hf))))
end

/- AtlasTraceTurn71 -/
section
theorem raw_partial(h:Bound Q₁ d w₁ (seedCap a₁))(j:Fin 5):
  Bound (pderiv j Q₁) d w₁ (seedCap a₁):=by
 apply bound_iff.mpr
 intro e he
 obtain⟨h₀,h₁,h₂,h₃⟩:=bound_iff.mp h _ (support_partial he)
 simp only[Finsupp.add_apply] at *
 exact⟨by omega,by omega,by omega,by omega⟩
theorem Grant.usable(h:Grant g w₀ Γ d w₁ a₁ Q₁)
  (hm:∀F:Raw,Grant g w₀ Γ d w₁ a₁ F→Q₁.totalDegree≤F.totalDegree)
  (hd:d<p7000)(hj:i₀=0∨i₀=1∨i₀=2)(hv:degreeOf i₀ Q₁≠0):
  ∃z∈Γ,eval (physicalPoint g w₀ z) (pderiv i₀ Q₁)≠0:=by
 have hx:degreeOf i₀ Q₁<p7000:=by
  apply lt_of_le_of_lt _ hd
  apply degreeOf_le_iff.mpr
  intro e he
  have ht:=(bound_iff.mp h.2.1 _ he).1
  rcases hj with rfl | rfl | rfl<;>omega
 have hn:pderiv i₀ Q₁≠0:=by
  apply MvPolynomial.pderiv_ne_zero_of_natCast_ne_zero
  rw[Ne,CharP.cast_eq_zero_iff BaseField p7000]
  exact fun hh=>hx.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hv) hh)
 by_contra! hh
 exact(partial_smaller hn).not_ge (hm _ ⟨hn,raw_partial h.2.1 _,hh⟩)
theorem drift_steps(hv:degreeOf 1 Q₁=0)(hw:degreeOf 2 Q₁=0):
  degreeOf 2 (Flow.move Q₁)=0∧pderiv 1 (Flow.move Q₁)=pderiv 0 Q₁:=by
 have hd {F:Raw} (h:degreeOf 1 F=0):pderiv 1 F=0:=
  MvPolynomial.pderiv_eq_zero_of_notMem_vars (fun hm=>mem_vars_iff_degreeOf_ne_zero.mp hm h)
 have hx (j:Fin 5):degreeOf j (pderivX Q₁)≤degreeOf j Q₁:=
  degreeOf_le_iff.mpr fun _ h=>degreeOf_le_iff.mp le_rfl _ (support_pderivX_subset Q₁ h)
 rw[Flow.move,Flow.slope,hd hv,mul_zero,mul_zero,add_zero,Flow.drift]
 constructor
 · apply Nat.eq_zero_of_le_zero
   apply(MvPolynomial.degreeOf_add_le _ _ _).trans
   apply max_le ((hx _).trans hw.le)
   apply(MvPolynomial.degreeOf_mul_le _ _ _).trans
   have hh:=(deriv_degree 2 0 Q₁).trans hw.le
   simpa[MvPolynomial.degreeOf_X] using hh
 rw[map_add,hd (Nat.eq_zero_of_le_zero ((hx _).trans hv.le)),MvPolynomial.pderiv_mul,
  hd (Nat.eq_zero_of_le_zero ((deriv_degree 1 0 Q₁).trans hv.le)),pderiv_X_self]
 simp
theorem doubled_nonzero{z:K}(h:eval (physicalPoint g w₀ z) Q₁≠0):
  eval (physicalPoint g w₀ z) (2*Q₁)≠0:=by
 have hn:((2:ℕ):BaseField)≠0:=by
  rw[Ne,CharP.cast_eq_zero_iff BaseField p7000]
  decide
 rw[map_mul,map_ofNat]
 exact mul_ne_zero (by simpa using hn) h
end

/- AtlasTraceMotion71 -/
section
theorem Grant.use_move(hG:Grant g w₀ Γ d w₁ a₁ Q₁)(hv:degreeOf 2 Q₁=0)
  (z:K)(hz:z∈Γ):eval (physicalPoint g w₀ z) (Flow.move Q₁)=0:=by
 rw[move_eval _ _ _ _ hv,hG.2.2 _ hz,dX_zero]
theorem grant_motion(hg:∃Q:Raw,Grant g w₀ Γ d w₁ a₁ Q)
  (hc:a₁<Γ.card)(hd:d<p7000):
  ∃F:Raw,Bound F d (w₁+2) (seedCap a₁) ∧
   (∀z∈Γ,eval (physicalPoint g w₀ z) F=0) ∧
   ∃z∈Γ,eval (physicalPoint g w₀ z) (pderiv 2 F)≠0:=by
 obtain⟨H,hH,hm⟩:=Grant.least hg
 by_cases hw:degreeOf 2 H=0
 · by_cases hv:degreeOf 1 H=0
   · have h₀:degreeOf 0 H≠0:=fun e=>hc.not_ge (hH.seed_only e hv hw)
     obtain⟨z,hz,hz'⟩:=hH.usable hm hd (.inl rfl) h₀
     obtain⟨hu,hv'⟩:=drift_steps hv hw
     refine⟨Flow.move (Flow.move H),hH.2.1.move.move,fun i hi=> ?_,z,hz,?_⟩
     · rw[move_eval _ _ _ _ hu,hH.use_move hw _ hi,dX_zero]
     rw[active_slope hu,Flow.slope,hv']
     exact doubled_nonzero hz'
   obtain⟨z,hz,hz'⟩:=hH.usable hm hd (.inr (.inl rfl)) hv
   refine⟨Flow.move H,hH.2.1.move.mono_idx (by omega),hH.use_move hw,z,hz,?_⟩
   rw[active_slope hw,Flow.slope]
   exact doubled_nonzero hz'
 exact⟨H,hH.2.1.mono_idx (by omega),hH.2.2,hH.usable hm hd (.inr (.inr rfl)) hw⟩
theorem Trace.payment(tr:Trace g w₀ Γ k d (2*m+2) a₁ q)
  (pk:Ruling.Tuned.Agreement g w₀ Δ h)(hh:h≤5526)(hΓ:Γ⊆Δ)
  (hd:2*m+2≤d)(hl:d<p7000)(hq:0≤q)
  (hn:q+1<grantSize d m a₁)(hc:a₁<Γ.card):
  (Γ.card:ℚ)≤263573*q:=by
 by_cases ht:(Γ.card:ℚ)≤q
 · linarith
 obtain⟨H,hH,hz,hv⟩:=grant_motion (tr.grant (m:=m) (by omega) (by omega) hq hn (lt_of_not_ge ht)) hc hl
 let δ:=Γ.filter (fun z=>eval (physicalPoint g w₀ z) (pderiv 2 H)=0)
 have hs:δ⊆Γ:=Finset.filter_subset ..
 have h₁:=tr.proper hs (raw_partial hH 2) (fun z h=>(mem_filter.mp h).2) hv
 have h₂:=tr.regular (by omega) hd (by omega:2*m+2=2*(m+1))
  (Finset.sdiff_subset (s:=Γ) (t:=δ)) pk hh hΓ hH
  (fun i hi=>hz i (mem_sdiff.mp hi).1)
  (fun i hi he=>(mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,he⟩))
 have he:((Γ \ δ).card:ℚ)+δ.card=Γ.card:=by exact_mod_cast card_sdiff_add_card_eq_card hs
 linarith only[h₁,h₂,he]
end

/- AtlasTraceJet71 -/
section
theorem jet_trace(pk:Ruling.Tuned.Agreement g w₀ Δ h)(hs:Γ⊆Δ)(hp:P.IsPrime)
  (hd:dim (jetIdeal P)=1)(hz:On g w₀ P Γ):
  Nonempty (Trace g w₀ Γ 0 11003 3612 0 (11003*jetMass P)):=by
 refine⟨threeSlots,(fun _=>0),fun i=>Fin.elim0 i,jetIdeal P,hp.comap _,hd,
  jets g w₀,Ruling.Tuned.jets_inj pk hs,?_,?_,?_⟩
 · intro z h' f hf
   rw[MvPolynomial.aeval_eq_eval,jets_eval,←MvPolynomial.aeval_eq_eval]
   exact hz z h' (fromJet f) hf
 · let D:=boxSpace threeSlots Ω 11003 3612 (fun _=>0)
   have hd':Good D:=box_good ..
   have he:D^8=jetBox:=by
    unfold D jetBox paddedBox
    rw[show 3612=2*1806 from rfl,box_power_eq threeSlots (by decide:2*1806≤11003)]
    congr 1
    funext i
    exact Fin.elim0 i
   rw[jetMass,←he,deg_pow hd',hd,deg,hd,List.replicate_one]
   exact le_of_eq (by simp only[D];norm_num;ring)
 intro n F hF
 obtain⟨f,hf,rfl⟩:=pull_jet (d:=11003) (w:=3612) (n:=n) hF
 exact⟨f,hf,fun z=>jets_eval ..⟩
theorem jet_count(pk:Ruling.Tuned.Agreement g w₀ Δ h)(hh:h≤5526)(hs:Γ⊆Δ)(hp:P.IsPrime)
  (hd:dim (jetIdeal P)=1)(hz:On g w₀ P Γ)(hc:jetMass P≤2600000):
  (Γ.card:ℚ)≤2900093719*jetMass P:=by
 have hx:=jetMass_nn P
 rcases Γ.eq_empty_or_nonempty with rfl | h₀
 · simp only[card_empty,Nat.cast_zero]
   exact mul_nonneg (by norm_num) hx
 obtain⟨tr⟩:=jet_trace pk hs hp hd hz
 have hm:11003*jetMass P+1<grantSize 11003 1805 0:=by
  norm_num[grantSize];linarith only[hc]
 have hu:=Trace.payment (m:=1805) tr pk hh hs Dp Dp
  (mul_nonneg (by norm_num) hx) hm (card_pos.mpr h₀)
 linarith only[hu,hx]

/-- On the forward side the larger edge bound requires more interpolation slots.
Here the fourth power of the test box is the full jet box. -/
theorem jet_trace_four(pk:Ruling.Tuned.Agreement g w₀ Δ h)(hs:Γ⊆Δ)(hp:P.IsPrime)
  (hd:dim (jetIdeal P)=1)(hz:On g w₀ P Γ):
  Nonempty (Trace g w₀ Γ 0 22006 7224 0 (22006*jetMass P)):=by
 refine⟨threeSlots,(fun _=>0),fun i=>Fin.elim0 i,jetIdeal P,hp.comap _,hd,
  jets g w₀,Ruling.Tuned.jets_inj pk hs,?_,?_,?_⟩
 · intro z h' f hf
   rw[MvPolynomial.aeval_eq_eval,jets_eval,←MvPolynomial.aeval_eq_eval]
   exact hz z h' (fromJet f) hf
 · let D:=boxSpace threeSlots Ω 22006 7224 (fun _=>0)
   have hd':Good D:=box_good ..
   have he:D^4=jetBox:=by
    unfold D jetBox paddedBox
    rw[show 7224=2*3612 from rfl,box_power_eq threeSlots (by decide:2*3612≤22006)]
    congr 1
    funext i
    exact Fin.elim0 i
   rw[jetMass,←he,deg_pow hd',hd,deg,hd,List.replicate_one]
   exact le_of_eq (by simp only[D];norm_num;ring)
 intro n F hF
 obtain⟨f,hf,rfl⟩:=pull_jet (d:=22006) (w:=7224) (n:=n) hF
 exact⟨f,hf,fun z=>jets_eval ..⟩
theorem jet_count_four(pk:Ruling.Tuned.Agreement g w₀ Δ h)(hh:h≤5526)(hs:Γ⊆Δ)(hp:P.IsPrime)
  (hd:dim (jetIdeal P)=1)(hz:On g w₀ P Γ)(hc:jetMass P≤3160590):
  (Γ.card:ℚ)≤5800187438*jetMass P:=by
 have hx:=jetMass_nn P
 rcases Γ.eq_empty_or_nonempty with rfl | h₀
 · simp only[card_empty,Nat.cast_zero]
   exact mul_nonneg (by norm_num) hx
 obtain⟨tr⟩:=jet_trace_four pk hs hp hd hz
 have hm:22006*jetMass P+1<grantSize 22006 3611 0:=by
  norm_num[grantSize];linarith only[hc]
 have hu:=Trace.payment (m:=3611) tr pk hh hs Dp Dp
  (mul_nonneg (by norm_num) hx) hm (card_pos.mpr h₀)
 linarith only[hu,hx]
end
end Iris71.Certificate.Corridor.Section
end
end
end
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:Layers (value M)}
variable{g:Decoders}{w₀:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R
section
variable{τ:ℚ}{z₀:K}{h:ℕ}{J:Ideal R}
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
structure Interval(z τ μ E:ℚ):Prop where
 live:0≤τ
 order:τ<z
 limit:∃m,z< m∧m<μ ∧
  house*E^2*(1673/10000)≤40000000*(m-z+1673/10000*(z-τ))*(z-τ)

theorem Quick.small(hf:Quick N C z τ P)(ss:WindowSurvey N G C E rows)
  (sd:Interval z τ (value M) E):area5 P 3≤40000000:=by
 obtain⟨hs,hg,m,hz,hu,hc⟩:=sd
 have hh:=speed (I₀:={P}) (J₀:=∅) ss hs hg.le hz hu
  (by simpa using hf) (by simp)
 simp only[sum_singleton,sum_empty,mul_zero,add_zero,fiveCost] at hh
 have hp:=house_pos
 have he:=ss.scale.large
 have ht:=sub_pos.mpr hg
 have hm:=sub_pos.mpr hz
 have hv:0<(m-z+1673/10000*(z-τ))*(z-τ):=by positivity
 apply le_of_mul_le_mul_left _ hv
 have h₀:house*E^(5-3-divLevel P)≤house*E^2:=by
  refine mul_le_mul_of_nonneg_left ?_ hp.le
  unfold divLevel
  split
  · simp only[show 5-3-1=1 from rfl,pow_one]
    have hh:=ss.scale.ratio
    have h₁:1≤E:=by
     have hw:C≤G:=by
      have h₀:=ss.weights.high 3
      rw[ss.weights.first] at h₀
      exact h₀
     have h₀:(C:ℚ)≤G:=by exact_mod_cast hw
     rw[hh] at h₀
     have hpos:(0:ℚ)<C:=by exact_mod_cast ss.scale.pos
     nlinarith only[hpos,h₀]
    nlinarith
  exact le_rfl
 have hpos:0<house*E^(5-3-divLevel P):=by positivity
 rw[show area5 P 3/(house*E^(5-3-divLevel P))*(z-τ) =
  area5 P 3*(z-τ)/(house*E^(5-3-divLevel P)) by ring,←mul_div_assoc] at hh
 have h₁:=(div_le_iff₀ hpos).mp hh
 linarith only[h₁,hc,mul_le_mul_of_nonneg_right h₀ (by norm_num:(0:ℚ)≤1673/10000)]
theorem Quick.axis_light(hf:Quick N C z τ P)(ss:WindowSurvey N G C E rows)(sd:Interval z τ (value M) E)
  (hd:dim (jetIdeal P)=3):TwoLight P:=by
 by_contra hn
 have h:=jet_cost hf.prime hn (hf.dimP.trans hd.symm)
 rw[jetMass_top hf.prime hd,hf.dimP] at h
 have he:=h.trans (hf.small ss sd)
 norm_num[p7000,Dual.V] at he
theorem Quick.linked_light(hf:Quick N C z τ P)(ss:WindowSurvey N G C E rows)(sd:Interval z τ (value M) E)
  (hd:dim (jetIdeal P)=2):OneLight P:=by
 by_contra hn
 have h:=double_seed_price hf.prime hf.dimP hd hn
 have he:=(mul_le_mul_of_nonneg_left (jetMass_floor hf.prime)
  (mul_nonneg (mul_nonneg (by norm_num) (show 0≤Settlement.B by norm_num[Settlement.B])) (Nat.cast_nonneg _))).trans
  (h.trans (hf.small ss sd))
 norm_num[hd,p7000,Settlement.B] at he
theorem Quick.is_parent(hf:Quick N C z τ P)(ss:WindowSurvey N G C E rows)(sd:Interval z τ (value M) E)
  (hs:seedIdeal P= ⊥)(hv:Nonconstant P 0)(hd:dim (jetIdeal P)≠1):
  ∃axis,Parent P axis:=by
 have hh:=jet_dimension hf.prime
 have he:=hf.dimP
 have:dim (jetIdeal P)=2∨dim (jetIdeal P)=3:=by omega
 rcases this with h | h
 · exact⟨false,hf.prime,he,hs,hv,h,hf.linked_light ss sd h⟩
 exact⟨true,hf.prime,he,hs,hv,h,hf.axis_light ss sd h⟩
theorem Quick.nograph(hf:Quick N C z τ P)(ss:WindowSurvey N G C E rows)(sd:Interval z τ (value M) E)
  (hs:Nonconstant P 3)(hm:P≤ stamp g w₀ z₀):pEquation∉P:=by
 intro he
 have h₀:area5 P 3≤42468807:=by
  exact(hf.small ss sd).trans (by norm_num)
 have h:=graph_minimum (d:=2) hf.prime hf.dimP hs he hm
 have hh:=(mul_le_mul_of_nonneg_left h (show 0≤Settlement.B by norm_num[Settlement.B])).trans
  ((edge_t hf.dimP).trans h₀)
 norm_num[p7000,Settlement.B] at hh
theorem Quick.dependent_count(hf:Quick N C z τ P)(ss:WindowSurvey N G C E rows)(sd:Interval z τ (value M) E)
  (hi:seedIdeal P≠ ⊥)(hs:Nonconstant P 3)(hz:On g w₀ P Γ):
  (Γ.card:ℚ)≤371882391*area5 P 3:=by
 rcases Γ.eq_empty_or_nonempty with rfl|⟨z,hz'⟩
 · simpa using mul_nonneg (show(0:ℚ)≤371882391 by norm_num)
    ((show(0:ℚ)≤(14448/88024)^3 by positivity).trans (area5_floor hf.prime hf.dimP))
 have he:=hf.nograph ss sd hs (g:=g) (w₀:=w₀) (z₀:=z) (fun _ h=>hz z hz' _ h)
 have hh:=surface_charge hf.prime hf.dimP hi he hz
 have hl:=(edge_three hf.prime hf.dimP hs).1
 have ht:=edge_t (d:=2) hf.dimP
 norm_num[p7000,Settlement.A,Settlement.B] at hh hl ht
 linarith only[hh,hl,ht,Nat.cast_nonneg (α:=ℚ) Γ.card]
theorem mass_two_extra(hp:P.IsPrime)(hd:dim P=3)(ht:dim (jetIdeal P)=1):
  jetMass P≤degreeG P:=by
 have hm:=jet_steps hp 3
 rw[first_base] at hm
 have hb:dim (base (n:=4) P)=2:=by have:=base_step (n:=4) hp;omega
 have he:base (n:=3) (base (n:=4) P)=jetIdeal P:=by rw[←first_base,extra_base]
 have hp':(base (n:=4) P).IsPrime:=hp.comap _
 have h₁:=cylinder_bound (n:=3) hp' (by rw[he,hb,ht])
  (l:=[jetBox]) (by simpa[ProperList] using jet_box_good) (by rw[he,ht];rfl)
 rw[he,List.map_cons,List.map_nil] at h₁
 have hl:ProperList [ray Ω 3,carry (incl Ω 3) jetBox]:=by
  apply ProperList.cons
  · simpa[ProperList] using carry_good (incl Ω 3) jet_box_good
  exact varied_good _
 have h₂:=cylinder_bound (n:=4) hp (by rw[hd,hb]) hl (by rw[hb];rfl)
 have hs:=carry_ray 3
 rw[projectVar_s,segment,←S_varied] at hs
 have hy:=carry_jet 3
 rw[projectVar_s] at hy
 rw[List.map_cons,List.map_cons,List.map_nil,hs,hy,show ray Ω 4=T from T_varied.symm] at h₂
 have hv : mixed P [T,S,«Y»] = mixed P [«Y»,S,T] :=
  mixed_perm ((repeat_pair S_good jet_good).cons T_good) hd.le
   (((List.Perm.swap «Y» S []).cons T).trans ((List.Perm.swap «Y» T [S]).trans
    ((List.Perm.swap S T []).cons «Y»)))
 rw[jetMass,ht,deg,ht,List.replicate_one,pow_one,degreeG,←hv]
 exact div_le_div_of_nonneg_right (h₁.trans h₂) (by norm_num)
theorem Quick.jet_min(hf:Quick N C z τ P)(ht:dim (jetIdeal P)=1)(hs:Nonconstant P 3):
  600*jetMass P≤area5 P 3:=by
 have h:=mass_two_extra hf.prime hf.dimP ht
 obtain⟨h₁,h₂⟩:=edge_three hf.prime hf.dimP hs
 norm_num[Settlement.A,Settlement.B] at h₁ h₂
 linarith only[h₁,h₂,h,jetMass_nn P]
theorem two_one(hv:TwoLight P):OneLight P:=by
 by_contra hn
 obtain⟨F,hF,H,_,hh⟩:=hv
 obtain⟨h₀,h₁⟩:=one_free hn hF
 exact hh (P.sub_mem (P.mul_mem_right _ h₀) (P.mul_mem_right _ h₁))

theorem fixed_at_zero(hz:On g w₀ P Γ)(hu:¬ Nonconstant P 0)
  (p:Ruling.Tuned.Agreement g w₀ Δ h)(hΓ:Γ⊆Δ):
  (Γ.card:ℚ)≤1:=by
 obtain⟨r,B,V,F,a,hp,_⟩:=p
 obtain⟨c,hc⟩:=not_forall_not.mp hu
 have he (z) (hx:z∈Γ):point g w₀ z 0=c:=by
  simpa only[map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C,sub_eq_zero,
   Algebra.algebraMap_self_apply] using hz z hx _ hc
 suffices Γ.card≤1 by exact_mod_cast this
 apply Finset.card_le_one.mpr
 intro x hx y hy
 exact hp.inj (hΓ hx) (hΓ hy) (Ruling.Tuned.embed_injective ((he x hx).trans (he y hy).symm))
theorem Quick.others(hf:Quick N C z τ P)(ss:WindowSurvey N G C E rows)(sd:Interval z τ (value M) E)
  (pk:Ruling.Tuned.Agreement g w₀ Δ h)(ht:Span72 h)(hs:Γ⊆Δ)(hz:On g w₀ P Γ)
  (hb:¬ ∃axis,Parent P axis):(Γ.card:ℚ)≤extra3 P:=by
 have h₀:=area5_floor hf.prime hf.dimP
 have h₁:0≤area5 P 3:=by linarith only[h₀]
 have h₂:6700000*area5 P 3≤extra3 P:=by
  unfold extra3
  split<;>linarith only[h₁]
 have h₃:1≤extra3 P:=by linarith only[h₀,h₂]
 by_cases hv:Nonconstant P 0
 case neg=>exact(fixed_at_zero hz hv pk hs).trans h₃
 by_cases ha:Nonconstant P 3
 case neg=>exact(single_s hz ha).trans h₃
 by_cases hj:dim (jetIdeal P)=1
 · have h₄:=hf.jet_min hj ha
   have h₅:=hf.small ss sd
   have h₆:=jet_count pk ht.high hs hf.prime hj hz (by linarith only[h₄,h₅])
   linarith only[h₄,h₆,h₁,h₂]
 have hn:seedIdeal P≠ ⊥ := fun he=>hb (hf.is_parent ss sd he hv hj)
 have h₄:=hf.dependent_count ss sd hn ha hz
 have ho:OneLight P:=by
  have hl:=jet_dimension hf.prime
  have hd:=hf.dimP
  have he:dim (jetIdeal P)=2∨dim (jetIdeal P)=3:=by omega
  exact he.elim (hf.linked_light ss sd) (fun h=>two_one (hf.axis_light ss sd h))
 rw[extra3,if_pos ho]
 linarith only[h₁,h₄]
end
section
variable{τ:ℚ}{z₀:K}{J:Ideal R}
section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
theorem Late.threeJets(hl:Late N C z P 1 τ)(q:Weigh N G C):
  Nonempty (Probe N whole P 5 (normal5 1 G C 1)):=by
 let:=hl.prime.comap whole
 obtain⟨v,hv,hsize,_⟩:=Solves.complete p7000
  (solves_all (geomPoint (P.comap whole)) N.w) N.bound (fun i _=>q.high i)
  (by rw[ker_geomPoint];change dim P≤_;simp[hl.dimP])
 rw[ker_geomPoint] at hsize
 have hh:v.card=1:=hsize.trans hl.dimP
 obtain⟨i,he⟩:=card_eq_one.mp hh
 refine get_probe (restriction_id ..) hl.prime q.valid hv (fun i _=>q.high i) hsize.ge
  (r:=0) rfl (Fintype.card_fin _) ?_
 rw[hsize,Nat.sub_self,pow_zero,mul_one,he]
 exact scale_one q i
variable{j₁ i₁:Bin}{cost e h:ℕ}{D:Settlement.Frame}
theorem uniform(ss:WindowSurvey N G C D.slope rows)(s:D.safe cost)(hm:D.mass<value M)
  (hd:d≤2)(hb:d+b₁≤5)
  (hl:∀i∈A₀,Late N C D.gate i d median)
  (hp:∀i∈A₀,Nonempty (Probe N whole i 5 (normal5 b₁ G C d))):
  (∑i∈A₀,area5 i d)≤house*D.slope^(5-d-b₁)*D.blend (markAt d)/width5 D.cut d median:=by
 have hg:D.cut<D.gate:=(Settlement.Frame.ordered s).2.1
 have hc:median<D.cut:=by
  rw[show median=Settlement.mid by norm_num[median,Settlement.mid,value,rat]]
  exact s.2.2.1.trans s.2.2.2.1
 have hz:=hc.trans hg
 have ht:=s.2.2.2.2.1
 have hv:=mark_le hz hd
 have hn:0≤ markAt d:=by
  have h₀:=lastAt_pos.le
  have h₁:=h₀.trans last_lt.le
  interval_cases d<;>first | exact le_rfl | exact h₀ | exact h₁
 have hh:=Focus.offset (L:=id) (U:=A₀) (b₀:=D.gate) (x₀:=markAt d)
  (z:=fun _=>markAt d) (q:=fun i=>fiveCost b₁ D.slope i d)
  (k:=fun _=>d) (y₀:=fun _=>stair D.gate median)
  (ℓ:=fun i=>fiveCost b₁ D.slope i d*width5 D.gate d median) (fun _=>0) ss.five
  (fun i hi j hj h=>prime_eq_of_dim (hl i hi).prime (hl j hj).prime.ne_top h
   (by rw[(hl i hi).dimP,(hl j hj).dimP]))
  (fun a _ i hi=>(hl i hi).site ss.scale hb (hp i hi) a)
  (fun _ ha _ _=>reach hz hd le_rfl ha)
  (fun _ _ _ _=>le_rfl)
  (fun _ _ _ _ j _ _ hj=>under hz hz.le j hj)
  (fun _ _=>Or.inl rfl) hn hv
  (fun i _=>mul_nonneg (fiveCost_nn s.1) (width5_pos hz le_rfl d).le)
  (fun _ _=>le_rfl) ht hm
  (fun a ha i _=>by rw[mul_zero,add_zero];exact(stair_eq hz hd hz.le ha _).le)
 simp only[sum_const_zero,mul_zero,add_zero,fiveCost,←sum_mul,←sum_div] at hh
 have hx:0<D.mass-D.gate+1673/10000*(D.gate-markAt d):=
  add_pos_of_pos_of_nonneg (sub_pos.mpr ht) (mul_nonneg (by norm_num) (sub_nonneg.mpr hv))
 have hu:=(le_div_iff₀ hx).mpr (by rw[mul_comm];exact hh:
   ((∑i∈A₀,area5 i d)/(house*D.slope^(5-d-b₁))*width5 D.gate d median) *
    (D.mass-D.gate+1673/10000*(D.gate-markAt d))≤1673/10000)
 have hw:width5 D.cut d median≤width5 D.gate d median:=by
  have hp:=lastAt_pos
  have hq:=hp.trans last_lt
  have hr:=hq.trans begin_lt
  have h₁:=sub_pos.mpr last_lt
  have h₂:=sub_pos.mpr (last_lt.trans begin_lt)
  have h₃:=sub_pos.mpr begin_lt
  interval_cases d<;>simp only[width5] <;>
   apply mul_le_mul_of_nonneg_left<;>first | positivity | linarith only[hg]
 apply(le_div_iff₀ (width5_pos hc le_rfl _)).mpr
 apply le_trans (mul_le_mul_of_nonneg_left hw (sum_nonneg (fun i _=>area5_nn i d)))
 rw[div_mul_eq_mul_div] at hu
 rw[mul_comm (house*_)]
 exact(div_le_iff₀ (mul_pos house_pos (pow_pos s.1 _))).mp hu

theorem line_limit(ss:WindowSurvey N G C D.slope rows)(s:D.safe cost)(hm:D.mass<value M)
  (hl:∀i∈A₀,Late N C D.gate i 1 median):
  (∑i∈A₀,area5 i 1)≤D.lines:=by
 have hh:=uniform ss s hm (by decide:1≤2) (by decide:1+1≤5) hl
  (fun i hi=>(hl i hi).threeJets ss.weights)
 simp only[width5,markAt,show lastAt=Settlement.last by norm_num[lastAt,Settlement.last],
  show beginAt=Settlement.start by norm_num[beginAt,Settlement.start,value,rat],
  show median=Settlement.mid by norm_num[median,Settlement.mid,value,rat]] at hh
 exact hh

theorem surface_limit(ss:WindowSurvey N G C D.slope rows)(s:D.safe cost)(hm:D.mass<value M)
  (hl:∀i∈A₀,Late N C D.gate i 2 median):
  (∑i∈A₀,area5 i 2)≤D.surfaces:=by
 have hh:=uniform ss s hm (by decide:2≤2) (by decide:2+0≤5) hl
  (fun i hi=>(hl i hi).raw ss.weights Dp)
 simp only[width5,markAt,
  show beginAt=Settlement.start by norm_num[beginAt,Settlement.start,value,rat],
  show median=Settlement.mid by norm_num[median,Settlement.mid,value,rat]] at hh
 exact hh
end
section
variable{j₁ i₁:Bin}{cost e h:ℕ}{D:Settlement.Frame}
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
theorem jet_low_dim(hp:P.IsPrime)(hv:Nonconstant P 0)(hm:P≤ stamp g w₀ z₀):
  1≤dim (jetIdeal P):=by
 have ht:(jetIdeal P).IsPrime:=hp.comap _
 have hs:(jetIdeal (stamp g w₀ z₀)).IsPrime:=(stamp_prime ..).comap _
 by_contra! hd
 have he:=prime_eq_of_dim ht hs.ne_top (Ideal.comap_mono hm) (by omega)
 let f:JetRing:=MvPolynomial.X 0-MvPolynomial.C (point g w₀ z₀ 0)
 have hw (D₀:Ideal R):f∈jetIdeal D₀↔shiftCoord 0 (point g w₀ z₀)∈D₀:=by
  rw[jetIdeal,Ideal.mem_comap]
  unfold f
  rw[map_sub,MvPolynomial.rename_X,MvPolynomial.rename_C]
  rfl
 exact hv _ ((hw P).mp (he.symm ▸ (hw _).mpr (shiftCoord_in _ _)))
theorem Late.line_others(hl:Late N C D.gate P 1 median)(ss:WindowSurvey N G C D.slope rows)
  (s:D.safe cost)(hm:D.mass<value M)(pk:Ruling.Tuned.Agreement g w₀ Δ h)(ht:Span72 h)(hs:Γ⊆Δ)
  (hz:On g w₀ P Γ)(hb:¬ Line P):(Γ.card:ℚ)≤61/10*area5 P 1:=by
 have h₀:=area5_floor hl.prime hl.dimP
 have h₁:1≤61/10*area5 P 1:=by linarith only[h₀]
 rcases Γ.eq_empty_or_nonempty with rfl|⟨z,hz'⟩
 · exact le_trans (by simp) h₁
 by_cases hv:Nonconstant P 0
 case neg=>exact(fixed_at_zero hz hv pk hs).trans h₁
 by_cases h₃:Nonconstant P 3
 case neg=>exact(single_s hz h₃).trans h₁
 by_cases h₄:Nonconstant P 4
 case neg=>exact(single_t hz h₄).trans h₁
 have hn:¬TwoLight P:=fun h=>hb ⟨hl.prime,hl.dimP,hv,h₃,h₄,h⟩
 have hv':=jet_low_dim hl.prime hv (g:=g) (w₀:=w₀) (z₀:=z) (fun _ h=>hz z hz' _ h)
 have hd:=le_antisymm ((jet_dimension hl.prime).1.trans hl.dimP.le) hv'
 have hu:=jet_cost hl.prime hn (hl.dimP.trans hd.symm)
 rw[hl.dimP] at hu
 have h₂:area5 P 1≤8700000000000:=by
  have hh:=line_limit (A₀:={P}) ss s hm (by simpa using hl)
  simp only[sum_singleton] at hh
  obtain⟨_,_,_,_,_,_,_,_,_,hs,_⟩:=s
  norm_num[Settlement.scale] at hs
  linarith only[hh,hs]
 norm_num[p7000] at hu
 have hc:=jet_count pk ht.high hs hl.prime hd hz (by linarith only[hu,h₂])
 linarith only[h₀,hu,hc]
theorem Assignment.lines(sel:Assignment N C (gateTime j₁) g w₀ Γ cut)
  (ss:WindowSurvey N G C (e/1000) rows)(s:(Settlement.mkFrame M e i₁ j₁).safe cost)
  (pk:Ruling.Tuned.Agreement g w₀ Γ h)(ht:Span72 h):
  ((failsLine Γ cut).card:ℚ)≤33/1000*Settlement.scale:=by
 let D:=Settlement.mkFrame M e i₁ j₁
 have hgate:median<D.gate:=by
  rw[show median=Settlement.mid by norm_num[median,Settlement.mid,value,rat]]
  exact s.2.2.1.trans (Settlement.Frame.ordered s).2.2.1
 have hm:=Settlement.Frame.mass_upper s
 let B₀:=failsLine Γ cut
 let R₀:=B₀.image cut
 have hh (P) (hP:P∈R₀):Late N C D.gate P 1 median∧ ¬Line P:=by
  obtain⟨z,hz,rfl⟩:=mem_image.mp hP
  obtain⟨hz,hd,hb⟩:=mem_filter.mp hz
  have h:=(sel.has z hz).late hgate (by omega)
  rw[hd] at h
  exact⟨h,hb⟩
 have hl:=line_limit (A₀:=R₀) ss s hm (fun i hi=>(hh i hi).1)
 rw[←fiber_sum (I₀:=R₀) B₀ cut (fun i hi=>mem_image_of_mem _ hi)]
 have hs:B₀⊆Γ:=Finset.filter_subset ..
 calc
  _≤ ∑i∈R₀,61/10*area5 i 1:=sum_le_sum fun i hi=>
   (hh i hi).1.line_others ss s hm pk ht (fun _ hz=>hs (fiber_mem.mp hz).1)
    (sel.fiber_on hs) (hh i hi).2
  _≤_:=by
   rw[←mul_sum]
   obtain⟨_,_,_,_,_,_,_,_,_,hs,_⟩:=s
   exact(mul_le_mul_of_nonneg_left hl (by norm_num)).trans hs
end
end
end Iris71.Certificate.Corridor.Section
end
section
/- AtlasTraceFour71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable{J P:Ideal R}{L:List System}{U V:System}
variable{n i j G C:ℕ}{N:Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable{axis:Bool}{d:ℕ}
variable{E z s r b a x:ℚ}
variable{μ:ℚ}{rows:Layers μ}
variable{k l:ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable{F H:R}{i₀:Fin 5}
open Iris71.Dual (Entry Family Phase Catalog val)
open Iris71.Certificate (Parameters)
variable{p:Parameters}{c:Phase}{D₁:Catalog}
variable{ρ:Entry}
variable{tab:Layers (val p.mass)}
variable{κ:Type}{U₀:Finset κ}{M:κ→Ideal R}{ax:κ→Bool}
variable{w t count:κ→ℚ}{u:κ→Entry}{B₀:Finset κ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Certificate.Data
open Koala6971.Order2 (Source2)
variable{g:Decoders}{w₀:K}{Γ:Finset K}{h:ℕ}{U₁:Submodule K1_14.L Source2}
variable{J₁:Ideal R}{Γ':Finset K}{τ:ℚ}
open Iris71.Dual (Charged Active Frame Allocation Sheet Curve θ)
variable{J₀ I₀:Finset (Ideal R)}{f:Ideal R→Finset K}
variable{t₀:Ideal R→ℚ}
variable{O₀:Finset (Ideal R)}{owner:Ideal R→Ideal R}{bag:Ideal R→Finset K}
variable{Q:Motion}{u₀:Ideal R→Entry}{cost extra:ℚ}
variable{cut:K→Ideal R}{z₀:K}{Δ Λ:Finset K}{M₀:Ideal R}
open MvPolynomial (pderiv_X_self pderiv_X_of_ne)
variable{j₀:Fin 5}{S₀:Finset (Ideal R)}
local notation "whole" => AlgHom.id Ω R
open Flow Ruling
open MvPolynomial (eval aeval mem_vars_iff_degreeOf_ne_zero degreeOf_le_iff)
variable{d₀ w₁ a₁ m:ℕ}{Q₁ Q₂:Raw}{q:ℚ}{I₁:Finset K}
open Atlas71.Last
section
variable{m₀:Fin 4 →₀ ℕ}
theorem cast_mem(f:Ring4)(d w a:ℕ):
  incl Ω 4 f∈boxSpace slots Ω d w (seedCap a)↔
  f∈boxSpace fourSlots Ω d w (fun _=>a):=by
 rw[incl,boxSpace,boxSpace,MvPolynomial.mem_restrictSupport_iff,MvPolynomial.mem_restrictSupport_iff,
  MvPolynomial.support_rename_of_injective (Fin.castSucc_injective _)]
 have hh (m:Fin 4 →₀ ℕ):Finsupp.mapDomain Fin.castSucc m∈box slots d w (seedCap a)↔
   m∈box fourSlots d w (fun _=>a):=by
  let r:=Finsupp.mapDomain Fin.castSucc m
  have h₀:r 0=m 0:=Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 4) m 0
  have h₁:r 1=m 1:=Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 4) m 1
  have h₂:r 2=m 2:=Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 4) m 2
  have h₃:r 3=m 3:=Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 4) m 3
  have h₄:r 4=0:=Finsupp.mapDomain_of_notMem_range _ _ (by
   rintro ⟨i,h⟩;fin_cases i<;>contradiction)
  change (r 0+r 1+r 2≤d∧r 1+2*r 2≤w∧_)↔
   (m 0+m 1+m 2≤d∧m 1+2*m 2≤w∧_)
  rw[h₀,h₁,h₂]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro hs i
    fin_cases i
    exact h₃.ge.trans (hs 0)
  intro hs i
  fin_cases i
  · exact h₃.le.trans (hs 0)
  exact h₄.le
 constructor
 · exact fun h m hm=>(hh m).mp (h (mem_image.mpr ⟨m,hm,rfl⟩))
 intro h m hm
 obtain⟨t,ht,rfl⟩:=mem_image.mp hm
 exact(hh t).mpr (h ht)
theorem lift_cast(hf:F∈tile slots d w₁ (seedCap a₁) n):
  ∃f,f∈tile fourSlots d w₁ (fun _=>a₁) n∧incl Ω 4 f=F:=by
 have he:(fun i=>n*seedCap a₁ i)=seedCap (n*a₁):=by
  funext i;fin_cases i<;>simp[seedCap]
 rw[tile,he] at hf
 have hx:=((box_mem slots).mp hf).2.2 1
 rw[seed_wt] at hx
 have h₀:degreeOf 4 F=0:=Nat.eq_zero_of_le_zero hx
 have hh:∃f:Ring4,incl Ω 4 f=F:=by
  apply MvPolynomial.exists_rename_eq_of_vars_subset_range _ _ (Fin.castSucc_injective 4)
  intro i hi
  fin_cases i
  · exact⟨0,rfl⟩
  · exact⟨1,rfl⟩
  · exact⟨2,rfl⟩
  · exact⟨3,rfl⟩
  exact(mem_vars_iff_degreeOf_ne_zero.mp hi h₀).elim
 obtain⟨f,rfl⟩:=hh
 exact⟨f,(cast_mem f _ _ _).mp hf,rfl⟩
end

/- AtlasTraceCounts71 -/
section
theorem trace_area(hp:P.IsPrime)(hd:dim P=2)(ht:dim (jetIdeal P)=1)
  (hi:dim (removeOne i₀ P)=2)(hs:i₀=3∨i₀=4):
  jetMass P≤edgeCost (segment i₀) P 1:=by
 have hu:Good (segment i₀):=varied_good _
 have hh:=seed_deg hp (by rw[hd,ht]) (hd.trans hi.symm) hs (n:=1) (.inl rfl)
 rw[ht,List.replicate_one,Nat.cast_one,one_mul] at hh
 have hv:Good stageBox:=padded_good ..
 have hx:=mixed_mono (I:=P) (l:=[segment i₀]) (by simpa[ProperList] using hu)
  hd.le jet_good hv jet_wide
 rw[mixed_perm (repeat_pair jet_good hu) hd.le (List.Perm.swap ..),
   mixed_perm (repeat_pair hv hu) hd.le (List.Perm.swap ..)] at hx
 rw[jetMass,ht,edgeCost,List.replicate_one]
 exact div_le_div_of_nonneg_right (hh.trans hx) (by positivity)
theorem trace_reverse(hp:P.IsPrime)(hd:dim P=2)(ht:dim (jetIdeal P)=1)
  (hi:dim (removeOne 3 P)≠2):
  dim (base (n:=4) P)=1∧14448/88024≤edgeCost T P 1:=by
 have hm:=jet_steps hp 3
 obtain h|h:=select_seed hp (by omega)
 · omega
 have he:=trace_area hp hd ht (i₀:=4) (by omega) (.inr rfl)
 rw[segment,←T_varied] at he
 have hx:=jetMass_floor hp
 rw[ht,pow_one] at hx
 rw[←first_base]
 exact⟨by omega,hx.trans he⟩
theorem larger_room{d m a₁ n r:ℕ}(hd:2*m+2≤d)
  (h₀:n*d≤88024)(h₁:n*(2*m+2)≤28896)(h₂:n*a₁≤3120000+r):
  carry (incl Ω 4) ((boxSpace fourSlots Ω d (2*m+2) (fun _=>a₁))^n)≤ stageBox*S^r:=by
 rw [full_face,mul_right_comm _ (T^276800),mul_assoc «Y»,←pow_add,←seedBox]
 rw[show 2*m+2=2*(m+1) by omega,box_power_eq fourSlots (by omega:2*(m+1)≤d)]
 rintro _ ⟨f,hf,rfl⟩
 have hh:=(cast_mem f _ _ _).mpr (show f∈boxSpace fourSlots Ω (n*d) (n*(2*(m+1)))
  (fun _=>n*a₁) from hf)
 apply box_incl slots _ _ _ hh
 · exact h₀
 · rw[show 2*(m+1)=2*m+2 by omega];exact h₁
 intro i
 fin_cases i
 · exact h₂
 exact Nat.zero_le _

theorem broad_bound(hp:P.IsPrime)(hd:dim P=2)(hb:dim (base (n:=4) P)=1)
  {U:Submodule Ω Ring4}(hu':Good U){u r:ℕ}(hr:carry (incl Ω 4) (U^u)≤ stageBox*S^r)
  (hn:0<u){q:ℚ}(hy:88024*edgeCost T P 1 +
   (r:ℚ)*(88024/276800)*edgeCost S P 1≤(u:ℚ)*q):
  mixed (base P) [U]≤q:=by
 have hl:ProperList [U^u]:=by
  simpa[ProperList] using hu'.pow u
 have hh:=cylinder_bound (n:=4) hp (by rw[hb,hd]) hl (by simp[hb])
 rw[List.map_cons,List.map_nil,mixed_pow (l:=[]) (by simp[ProperList]) hb.le hu',
  show ray Ω 4=T from T_varied.symm] at hh
 have hv:=carry_good (incl Ω 4) (hu'.pow u)
 have hu:Good stageBox:=padded_good ..
 have step (r:ℕ) (h:carry (incl Ω 4) (U^u)≤ stageBox*S^r):
   mixed P [T,carry (incl Ω 4) (U^u)]≤ mixed P [T,stageBox]+r*mixed P [S,T]:=by
  have h₁:=mixed_mono (I:=P) (l:=[T]) (by simpa[ProperList] using T_good)
   hd.le hv (hu.mul (S_good.pow r)) h
  rw[mixed_perm (repeat_pair hv T_good) hd.le (List.Perm.swap ..),
    mixed_plus (J:=P) (L:=[T]) (by simpa[ProperList] using T_good) hd.le hu S_good r,
    mixed_perm (repeat_pair hu T_good) hd.le (List.Perm.swap ..)] at h₁
  exact h₁
 have h₁:=step r hr
 have h₂:=mixed_nonneg (I:=P) (repeat_pair (jet_good.mul (S_good.pow 3120000)) S_good) hd.le
 have h₃:276800*mixed P [S,T]≤ mixed P [S,stageBox]:=by
  rw[mixed_perm (repeat_pair S_good T_good) hd.le (List.Perm.swap ..),
   mixed_perm (repeat_pair S_good hu) hd.le (List.Perm.swap ..),full_face,
   mixed_plus (J:=P) (L:=[S]) (by simpa[ProperList] using S_good) hd.le
    (jet_good.mul (S_good.pow 3120000)) T_good 276800]
  push_cast
  linarith only[h₂]
 simp only[edgeCost,List.replicate_one] at hy
 apply le_of_mul_le_mul_left _ (show(0:ℚ)<u by exact_mod_cast hn)
 linarith only[hh,h₁,hy,mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℚ) r)]

theorem broad_local(pk:Ruling.Tuned.Agreement g w₀ Δ h)(hh:h≤5526)(hs:Γ⊆Δ)(hp:P.IsPrime)
  (hd:dim P=2)(hb:dim (base (n:=4) P)=1)(hz:On g w₀ P Γ)
  (u m d a₁ r:ℕ)(q:ℚ)(hd':2*m+2≤d)(hc:d<p7000)
  (h₀:u*d≤88024)(h₁:u*(2*m+2)≤28896)(h₂:u*a₁≤3120000+r)
  (ha:0<a₁)(hn:0<u)(hi:a₁<Γ.card)
  (hy:88024*edgeCost T P 1+(r:ℚ)*(88024/276800)*edgeCost S P 1≤(u:ℚ)*q)
  (hx:0≤q)(hm:q+1<grantSize d m a₁):
  (Γ.card:ℚ)≤263573*q:=by
 have bound:=broad_bound hp hd hb (box_good ..) (larger_room hd' h₀ h₁ h₂) hn hy
 suffices Nonempty (Trace g w₀ Γ 1 d (2*m+2) a₁ q) by
  exact Trace.payment this.some pk hh hs hd' hc hx hm hi
 refine⟨fourSlots,(fun _=>a₁),fun i=>ha,base (n:=4) P,hp.comap _,hb,
  fun z=>point g w₀ z ∘ Fin.castSucc,?_,?_,bound,?_⟩
 · intro z _ y _ he
   exact seed_injective g w₀ (congrFun he 3)
 · intro z h f hf
   rw[MvPolynomial.aeval_eq_eval,←MvPolynomial.eval_rename,←MvPolynomial.aeval_eq_eval]
   exact hz z h _ hf
 intro n F hF
 obtain⟨f,hf,rfl⟩:=lift_cast hF
 exact⟨f,hf,fun z=>(MvPolynomial.eval_rename ..).symm⟩
set_option maxHeartbeats 10000000 in
theorem broad_fee(pk:Ruling.Tuned.Agreement g w₀ Δ h)(hh:h≤5526)(hs:Γ⊆Δ)(hp:P.IsPrime)
  (hd:dim P=2)(ht:dim (jetIdeal P)=1)(hi:dim (removeOne 3 P)≠2)
  (hz:On g w₀ P Γ)(hc:edgeCost T P 1≤35650000):
  (Γ.card:ℚ)≤14860000000*edgeCost S P 1+29300000*edgeCost T P 1:=by
 have h₂:=edge_nn (d:=1) S_good hd
 obtain⟨hb,h₀⟩:=trace_reverse hp hd ht hi
 by_cases hΓ:200000<Γ.card
 case neg=>
  have h₃:(Γ.card:ℚ)≤200000:=by exact_mod_cast (not_lt.mp hΓ)
  linarith only[h₃,h₀,h₂]
 have step (u m d a₁ r:ℕ) (q:ℚ):=broad_local pk hh hs hp hd hb hz u m d a₁ r q
 by_cases hR:4349271*edgeCost T P 1≤1000000000*edgeCost S P 1
 · have hv:=step 247 57 356 12631 0 (356372470/1000000*edgeCost T P 1+0/1000000*edgeCost S P 1)
     Dp Dp Dp Dp Dp Dp Dp (by omega)
     (by push_cast;linarith only[h₀,h₂]) (by linarith only[h₀,h₂])
     (by norm_num[grantSize];linarith only[hc,h₀])
   linarith only[hv,h₀,h₂,hR]
 have hL:1000000000*edgeCost S P 1≤4349271*edgeCost T P 1:=(lt_of_not_ge hR).le
 by_cases hR:1964535*edgeCost T P 1≤1000000000*edgeCost S P 1
 · have hv:=step 481 29 183 68787 29966547 (183002080/1000000*edgeCost T P 1+19811923416/1000000*edgeCost S P 1)
     Dp Dp Dp Dp Dp Dp Dp (by omega)
     (by push_cast;linarith only[h₀,h₂]) (by linarith only[h₀,h₂])
     (by norm_num[grantSize];linarith only[hc,h₀,hL])
   linarith only[hv,h₀,h₂,hR]
 have hL:1000000000*edgeCost S P 1≤1964535*edgeCost T P 1:=(lt_of_not_ge hR).le
 by_cases hR:1399440*edgeCost T P 1≤1000000000*edgeCost S P 1
 · have hv:=step 602 23 146 103703 59309206 (146219270/1000000*edgeCost T P 1+31330017170/1000000*edgeCost S P 1)
     Dp Dp Dp Dp Dp Dp Dp (by omega)
     (by push_cast;linarith only[h₀,h₂]) (by linarith only[h₀,h₂])
     (by norm_num[grantSize];linarith only[hc,h₀,hL])
   linarith only[hv,h₀,h₂,hR]
 have hL:1000000000*edgeCost S P 1≤1399440*edgeCost T P 1:=(lt_of_not_ge hR).le
 by_cases hR:1162250*edgeCost T P 1≤1000000000*edgeCost S P 1
 · have hv:=step 656 21 134 119767 75447152 (134182927/1000000*edgeCost T P 1+36574131779/1000000*edgeCost S P 1)
     Dp Dp Dp Dp Dp Dp Dp (by omega)
     (by push_cast;linarith only[h₀,h₂]) (by linarith only[h₀,h₂])
     (by norm_num[grantSize];linarith only[hc,h₀,hL])
   linarith only[hv,h₀,h₂,hR]
 have hL:1000000000*edgeCost S P 1≤1162250*edgeCost T P 1:=(lt_of_not_ge hR).le
 by_cases hR:1013399*edgeCost T P 1≤1000000000*edgeCost S P 1
 · have hv:=step 687 20 128 129193 85635591 (128128094/1000000*edgeCost T P 1+39639902390/1000000*edgeCost S P 1)
     Dp Dp Dp Dp Dp Dp Dp (by omega)
     (by push_cast;linarith only[h₀,h₂]) (by linarith only[h₀,h₂])
     (by norm_num[grantSize];linarith only[hc,h₀,hL])
   linarith only[hv,h₀,h₂,hR]
 have hL:1000000000*edgeCost S P 1≤1013399*edgeCost T P 1:=(lt_of_not_ge hR).le
 by_cases hR:886832*edgeCost T P 1≤1000000000*edgeCost S P 1
 · have hv:=step 721 19 122 142891 99904411 (122085992/1000000*edgeCost T P 1+44064050181/1000000*edgeCost S P 1)
     Dp Dp Dp Dp Dp Dp Dp (by omega)
     (by push_cast;linarith only[h₀,h₂]) (by linarith only[h₀,h₂])
     (by norm_num[grantSize];linarith only[hc,h₀,hL])
   linarith only[hv,h₀,h₂,hR]
 have hL:1000000000*edgeCost S P 1≤886832*edgeCost T P 1:=(lt_of_not_ge hR).le
 by_cases hR:714527*edgeCost T P 1≤1000000000*edgeCost S P 1
 · have hv:=step 758 18 116 159568 117832544 (116126650/1000000*edgeCost T P 1+49434604361/1000000*edgeCost S P 1)
     Dp Dp Dp Dp Dp Dp Dp (by omega)
     (by push_cast;linarith only[h₀,h₂]) (by linarith only[h₀,h₂])
     (by norm_num[grantSize];linarith only[hc,h₀,hL])
   linarith only[hv,h₀,h₂,hR]
 have hL:1000000000*edgeCost S P 1≤714527*edgeCost T P 1:=(lt_of_not_ge hR).le
 have hv:=step 792 17 111 173296 134130432 (111141415/1000000*edgeCost T P 1+53856379668/1000000*edgeCost S P 1)
   Dp Dp Dp Dp Dp Dp Dp (by omega)
   (by push_cast;linarith only[h₀,h₂]) (by linarith only[h₀,h₂])
   (by norm_num[grantSize];linarith only[hc,h₀,hL])
 linarith only[hv,h₀,h₂]
theorem trace_forward(hp:P.IsPrime)(hd:dim P=2)(ht:dim (jetIdeal P)=1)
  (hi:dim (removeOne 3 P)=2):jetMass P≤edgeCost S P 1:=by
 have he:=trace_area hp hd ht hi (.inl rfl)
 rwa[segment,←S_varied] at he
end
end Iris71.Certificate.Corridor.Section
end
end
end
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
section
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:Layers (value M)}
variable{g:Decoders}{w₀:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R
variable{τ:ℚ}{z₀:K}{J:Ideal R}
section
variable{h:ℕ}{D:Settlement.Frame}
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
theorem still_static(hp:P.IsPrime)(hd:dim (jetIdeal P)=2)
  (hz:On g w₀ P Γ)(hs:Γ⊆Δ)(hx:jetMass P<11)
  (pk:Ruling.Tuned.Agreement g w₀ Δ h)(hn:264940000000000000=Δ.card)(ht:Span72 h):
  (Γ.card:ℚ)≤Ruling.Tuned.trimRate 84286*jetMass P^3:=by
 obtain⟨f,hf,he⟩:=prime_view hp jet_inj
  (show dim (jetIdeal P)+1=Fintype.card (Fin 3) by rw[hd,Fintype.card_fin])
 change Prime (fromJet f) at hf
 change jetIdeal P=Ideal.span {f} at he
 have hv:fromJet f∈P:=by
  change f∈jetIdeal P
  rw[he];exact Ideal.mem_span_singleton_self _
 have hnz:f≠0:=fun h=>hf.ne_zero (by rw[h,map_zero])
 have hh:jetMass P=staticFee slots (fromJet f):=by
  rw[jetMass,deg,hd,he,List.replicate_succ,List.replicate_one,jet_area_eq hnz];ring
 rw[hh] at hx ⊢
 exact Ruling.Tuned.static_tuned pk hn ht hf (fixed_jet f) hx hs (fun z h=>hz z h _ hv)

theorem defective(hp:P.IsPrime)(hd:dim P=2)(hm:¬ TwoLight P)
  (hj:dim (jetIdeal P)=2)
  (hz:On g w₀ P Γ)(hs:Γ⊆Δ)
  (pk:Ruling.Tuned.Agreement g w₀ Δ h)(hn:264940000000000000=Δ.card)(ht:Span72 h)
  (h₁:area5 P 2≤D.surfaces)(h₂:D.surfaces<11*Settlement.p):
  (Γ.card:ℚ)≤D.rate*area5 P 2:=by
 have hm':=jet_cost hp hm (hd.trans hj.symm)
 rw[hd] at hm'
 have hx:=jetMass_nn P
 have hp₀:0<Settlement.p:=by norm_num[Settlement.p]
 have he:jetMass P≤D.surfaces/Settlement.p:=by
  apply(le_div_iff₀ hp₀).mpr
  rw[mul_comm]
  exact hm'.trans h₁
 have hy:jetMass P<11:=he.trans_lt ((div_lt_iff₀ hp₀).mpr h₂)
 have hv:=still_static hp hj hz hs hy pk hn ht
 have hb:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx he 2) hx
 rw[←pow_succ] at hb
 have hr:16/10000*(D.surfaces/Settlement.p)^2*Settlement.scale/Settlement.p≤D.rate:=
  le_max_right _ _
 have hc:Ruling.Tuned.trimRate 84286≤16/10000*Settlement.scale:=by
  norm_num[Ruling.Tuned.trimRate,Dual.V,Settlement.scale]
 calc
  _≤_:=hv
  _≤_:=mul_le_mul_of_nonneg_right hc (pow_nonneg hx 3)
  _≤_:=mul_le_mul_of_nonneg_left hb (by norm_num[Settlement.scale]:(0:ℚ)≤16/10000*Settlement.scale)
  _=(16/10000*(D.surfaces/Settlement.p)^2*Settlement.scale/Settlement.p)*(Settlement.p*jetMass P):=by field_simp
  _≤_:=mul_le_mul hr hm' (mul_nonneg hp₀.le hx)
   ((show(0:ℚ)≤14175 by norm_num).trans (le_max_left _ _))

def includeSide(P:Ideal R):Prop:=Nonconstant P 3∧Nonconstant P 4∧OneLight P
def bothFees(J:Ideal R):=14860000000*edgeCost S J 1+29300000*edgeCost T J 1
def budgetSide(D:Settlement.Frame)(J:Ideal R):=
 D.rate*area5 J 2+if includeSide J then bothFees J else 0

theorem surplus(hp:P.IsPrime)(hd:dim P=2)
  (pk:Ruling.Tuned.Agreement g w₀ Δ h)(ht:Span72 h)(hn:264940000000000000=Δ.card)
  (hs:Γ⊆Δ)(hz:On g w₀ P Γ)(hb:¬ Surface P)
  (ha:area5 P 2≤D.surfaces)(hc:D.surfaces<11*Settlement.p)
  (h₅:includeSide P→edgeCost S P 1≤3160590)
  (h₆:includeSide P→edgeCost T P 1≤35650000):
  (Γ.card:ℚ)≤budgetSide D P:=by
 have h₀:=area5_floor hp hd
 have h₃':=area5_nn P 2
 have ht':=edge_nn (d:=1) T_good hd
 have hs':=edge_nn (d:=1) S_good hd
 have h₁:D.rate*area5 P 2≤budgetSide D P:=by
  apply le_add_of_nonneg_right
  split
  · unfold bothFees;positivity
  exact le_rfl
 have h₄':14175*area5 P 2≤D.rate*area5 P 2:=mul_le_mul_of_nonneg_right (le_max_left _ _) h₃'
 have h₂:1≤budgetSide D P:=by norm_num at h₀;linarith only[h₀,h₁,h₄']
 rcases Γ.eq_empty_or_nonempty with rfl|⟨z,hz'⟩
 · exact le_trans (by simp) h₂
 by_cases hv:Nonconstant P 0
 case neg=>exact(fixed_at_zero hz hv pk hs).trans h₂
 by_cases h₃:Nonconstant P 3
 case neg=>exact(single_s hz h₃).trans h₂
 by_cases h₄:Nonconstant P 4
 case neg=>exact(single_t hz h₄).trans h₂
 have hh₀:P≤ stamp g w₀ z:=fun _ h=>hz z hz' _ h
 have he:=jet_low_dim hp hv hh₀
 have hj:=(jet_dimension hp).1.trans hd.le
 by_cases hh:TwoLight P
 · have hi:includeSide P:=⟨h₃,h₄,two_one hh⟩
   have h₇:seedIdeal P≠ ⊥ := fun h=>hb ⟨hp,hd,h,hv,hh⟩
   have hf:pEquation∉P:=by
    intro he
    have hx:=(graph_minimum (d:=1) hp hd h₃ he hh₀).trans (h₆ hi)
    norm_num[p7000] at hx
   have hu:=edge_charge (d:=1) hp hd h₇ hf hz
   rw[budgetSide,if_pos hi,bothFees]
   norm_num[p7000] at hu
   linarith only[hu,ht',hs',h₄',h₃']
 by_cases hf:dim (jetIdeal P)=2
 · exact(defective hp hd hh hf hz hs pk hn ht ha hc).trans h₁
 have h₈:dim (jetIdeal P)=1:=by omega
 by_cases hL:OneLight P
 case neg=>
  have hy:=seed_price (n:=p7000) hp (by rw[hd,h₈]) (.inr ⟨rfl,hL⟩)
  rw[hd] at hy
  norm_num[p7000,Settlement.B] at hy
  norm_num[Settlement.p] at hc
  have ht':=jet_count pk ht.high hs hp h₈ hz (by linarith only[ha,hc,hy])
  linarith only[hy,ht',h₄',h₁,h₃']
 have hi:includeSide P:=⟨h₃,h₄,hL⟩
 rw[budgetSide,if_pos hi,bothFees]
 by_cases hI:dim (removeOne 3 P)=2
 · have hv':=trace_forward hp hd h₈ hI
   have hu:=jet_count_four pk ht.high hs hp h₈ hz (hv'.trans ((h₅ hi).trans (by norm_num)))
   linarith only[hu,h₄',h₃',hv',ht',hs']
 have hu:=broad_fee pk ht.high hs hp hd h₈ hI hz (h₆ hi)
 linarith only[hu,h₄',h₃']
end
section
variable{l₀:Projection}{j₁:Bin}
open MvPolynomial (pderiv)
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
local instance:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
namespace Projected
variable(l₀)
variable{s r₁:ℚ}{n:ℕ}
theorem surface_probe(q:Weigh N G C)(hp:P.IsPrime)(hi:independent l₀.e P)
  (hd:dim P=2)(h:OneLight P):Nonempty (Probe N l₀.π (l₀.image P) 4 (C*G^2)):=by
 letI:=(l₀.prime hp hi).comap l₀.π
 obtain⟨f,hf,hg⟩:=h
 obtain⟨i,hi',hw⟩:∃i,pderiv i f∉P∧N.w i=C:=by
  rcases hg with ht|ht
  · exact⟨3,ht,q.first⟩
  · exact⟨4,ht,q.second⟩
 have he:(univ.erase i).card=4:=by simp
 have hc:=l₀.center hp hi
 refine get_probe (u:=univ.erase i) l₀.direct (l₀.prime hp hi) q.valid ?_
  (fun j _=>q.high j) (by rw[he,hc,hd];decide) (r:=1) (by rw[hc];exact l₀.dimension hp hi) rfl ?_
 · apply exp_one (f:=f) N.bound
   · rwa[ker_geomPoint,hc]
   · rwa[ker_geomPoint,hc]
 erw [exp_erase N.w (mem_univ i)]
 rw[he,hc,hd,hw,show normalProduct N.w univ=1 by simp[normalProduct],one_mul]
theorem surface_depth{M₁:Ideal (MvPolynomial (Fin 4) (Generic 1))}
  (hp:P.IsPrime)(hi:independent l₀.e P)(hd:dim P=2)
  (ht:Later N C P 1 z s b r₁)(a:ℚ)
  (hm:M₁.IsPrime)(h:M₁<l₀.image P)(hu:dim M₁<4):
  childFloor a z s r₁ (dim M₁)≤height N l₀.π (unitC C) M₁:=by
 have hl:=l₀.lift_strict hp hi h
 have hh:=dim_strict (hm.comap l₀.π) hl hp.ne_top
 rw[hd,l₀.shift hm] at hh
 have h₀:2≤dim M₁:=by omega
 interval_cases he:dim M₁
 · exact ht.2.2.1 _ (hm.comap _) hl (by rw[l₀.shift hm,he])
 exact ht.2.1 _ (hm.comap _) hl (by rw[l₀.shift hm,he])
theorem edge_eq(hp:P.IsPrime)(hi:independent l₀.e P)(hd:dim P=2)
  (hw : stageBox = «Y» * l₀.v^l₀.m * l₀.u^n) (hs : mixed P [l₀.u,l₀.u] = 0) :
  deg (l₀.image P) l₀.D=88024*edgeCost l₀.u P 1:=by
 have he:=l₀.dimension hp hi
 rw[hd] at he
 have hj:dim (l₀.image P)=1:=Nat.succ.inj he
 have hf:=jet_good.mul (l₀.gv.pow l₀.m)
 have hh := l₀.proj hp hi (L:=[«Y» * l₀.v^l₀.m]) (by simpa [ProperList] using hf) hd.le
 rw[deg,hj,Projection.D,l₀.frame,edgeCost,List.replicate_one,List.replicate_one,hw]
 rw[mixed_perm (repeat_pair l₀.gu (hf.mul (l₀.gu.pow n))) hd.le (List.Perm.swap ..),
  mixed_plus (L:=[l₀.u]) (by simpa[ProperList] using l₀.gu) hd.le hf l₀.gu,
  hs,mixed_perm (repeat_pair hf l₀.gu) hd.le (List.Perm.swap ..),hh,List.map_cons,List.map_nil]
 unfold Projection.image
 ring
end Projected
def sideCost(l:Projection)(E:ℚ)(P:Ideal R):=edgeCost l.u P 1/(4*l.β*Dual.V*E^2)
def sideRent(l:Projection)(E:ℚ)(P:Ideal R):=(median-beginAt)*sideCost l E P
structure Side(N:Net Ω (Fin 5)) (C:ℕ) (j₁:Bin) (l:Projection) (P:Ideal R):Prop where
 pick:Pick N C (gateTime j₁) P
 size:dim P=2
 light:OneLight P
 free:independent l.e P
 edge:deg (l.image P) l.D=88024*edgeCost l.u P 1
theorem side_left(h:Pick N C (gateTime j₁) P)(hd:dim P=2)(hs:Nonconstant P 3)
  (hh:OneLight P):Side N C j₁ firstProjection P:=by
 have hi:independent firstProjection.e P:=independent_slotsS h.prime hs
 exact⟨h,hd,hh,hi,Projected.edge_eq firstProjection h.prime hi hd (n:=3120000) other_face (first_square h.prime hd hs)⟩
theorem side_right(h:Pick N C (gateTime j₁) P)(hd:dim P=2)(hs:Nonconstant P 4)
  (hh:OneLight P):Side N C j₁ secondProjection P:=by
 have hi:independent secondProjection.e P:=independent_slotsT h.prime hs
 exact⟨h,hd,hh,hi,Projected.edge_eq secondProjection h.prime hi hd (n:=276800) full_face (T_square h.prime hd hs)⟩
namespace Side
variable(q₀:Side N C j₁ l₀ P)
include q₀
theorem cost_nn(he:0<E):0≤ sideCost l₀ E P:=by
 have:=l₀.β_pos
 have:=Dual.V_pos
 exact div_nonneg (edge_nn l₀.gu q₀.size) (by positivity)
theorem rent_nn(he:0<E):0≤ sideRent l₀ E P:=
 mul_nonneg (sub_nonneg.mpr begin_lt.le) (q₀.cost_nn he)
theorem price_eq(hs:ScaleEq G C E):
  sideCost l₀ E P*(l₀.W:ℚ)/unitC C^(4-1)*(↑(C*G^2:ℕ):ℚ) =
   deg (l₀.image P) l₀.D:=by
 have hc:(0:ℚ)<C:=Nat.cast_pos.mpr hs.pos
 have he:=hs.large
 have hb:=l₀.β_pos
 have hv:=Dual.V_pos
 rw[q₀.edge,l₀.W_expr,sideCost,Atlas71.Physical.factor]
 push_cast
 rw[hs.ratio]
 field_simp
theorem site(q:Weigh N G C)(hs:ScaleEq G C E)(a:ℚ):
  Site N l₀.π l₀.D (unitC C) l₀.W 4 (l₀.image P) (baseTime beginAt (value 170000) 1)
   (sideCost l₀ E P) 1 (childFloor a beginAt (value j₁.gap) (median-beginAt)):=by
 have ht:=q₀.pick.later (by rw[q₀.size];decide) q₀.size.le (q₀.pick.over 3 Dp)
 rw[rankKid,q₀.size,show 2-1=1 from rfl] at ht
 have hp:=q₀.pick.prime
 exact⟨Nat.succ.inj ((l₀.dimension hp q₀.free).trans q₀.size),q₀.cost_nn hs.large,
  ⟨_,Projected.surface_probe l₀ q hp q₀.free q₀.size q₀.light,(q₀.price_eq hs).le⟩,
  (l₀.height_eq hp q₀.free).le.trans ht.1,fun _=>Projected.surface_depth l₀ hp q₀.free q₀.size ht a⟩
end Side
end
end
section
open Iris71.Geo
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:Layers (value M)}
variable{g J:Decoders}{w:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R
open Settlement
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
def screen(d:Settlement.Frame):=
 house*d.slope^2*(1673/10000) ≤
  40000000*(d.mass-d.gate+1673/10000*(d.gate-d.stop))*(d.gate-d.stop)∧d.surfaces<11*Settlement.p
instance (d:Settlement.Frame):Decidable (screen d):=by unfold screen;infer_instance
def checkList(ls:List Bin)(M e:ℕ):=
 ls.all fun i=>ls.all fun j=>
  if i.lo=j.lo∨i.hi=j.lo then decide (screen (mkFrame M e i j)) else true
set_option maxRecDepth 36000
set_option maxHeartbeats 4000000
def check(k M e:ℕ):=checkList (lane k) M e
theorem certified0:check 0 11912438 15959=true:=by decide+kernel
theorem certified1:check 1 12176043 16374=true:=by decide+kernel
theorem certified2:check 2 12559854 17484=true:=by decide+kernel
theorem certified3:check 3 12113000 16095=true:=by decide+kernel
theorem certified4:check 4 13706000 10751=true:=by decide+kernel
open Atlas71.Physical.Mixed.Numeric (band panel)
theorem certified(h m:ℕ):check (band h m) (panel h m).mass (panel h m).slope=true:=by
 unfold Atlas71.Physical.Mixed.Numeric.band Atlas71.Physical.Mixed.Numeric.panel
 split_ifs
 · exact certified0
 · exact certified1
 · exact certified2
 · exact certified3
 · exact certified4
variable{k e f:ℕ}{i j:Bin}{L:Layers (value M)}
variable{ls:List Bin}{limit:ℕ}
theorem envelope(s:Selection N G C ((e:ℚ)/1000) L f ls i j)
  (hs:(mkFrame M e i j).safe limit)(ok:checkList ls M e=true):
  (mkFrame M e i j).surfaces<11*Settlement.p:=by
 have h:=List.all_eq_true.mp (List.all_eq_true.mp ok i s.located.row) j s.located.chosen
 have he:i.lo=j.lo∨i.hi=j.lo:=s.located.adjacent.imp (fun h=>congrArg Bin.lo h) id
 have hw:screen (mkFrame M e i j):=by simpa only[ite_eq_left he,decide_eq_true_eq] using h
 exact hw.2

theorem pay_interval(s:Selection N G C ((e:ℚ)/1000) L f ls i j)
  (hs:(mkFrame M e i j).safe limit)(ok:checkList ls M e=true):
  Interval (gateTime j) (value i.stop) (value M) ((e:ℚ)/1000):=by
 have h:=List.all_eq_true.mp (List.all_eq_true.mp ok i s.located.row) j s.located.chosen
 have he:i.lo=j.lo∨i.hi=j.lo:=s.located.adjacent.imp (fun h=>congrArg Bin.lo h) id
 have hw:screen (mkFrame M e i j):=by simpa only[ite_eq_left he,decide_eq_true_eq] using h
 obtain⟨_,_,h₀,h₁,_⟩:=Frame.ordered hs
 exact⟨h₁.le,h₀,_,hs.2.2.2.2.1,Frame.mass_upper hs,hw.1⟩

def jobs(N:Net Ω (Fin 5))(C:ℕ)(i:Bin)(Γ:Finset K)(cut:K→Ideal R):=
 lineBill (kids (keepOnly N C i Γ cut) cut) (fun a=>closeTime i N C (seating N C i a))

def paid(d:Settlement.Frame):=d.j*d.blend 0+d.reserve*d.blend d.stop

theorem cost_bound(s:Selection N G C ((e:ℚ)/1000) L f ls i j)
  (hs:(mkFrame M e i j).safe limit)(ok:checkList ls M e=true)
  (sel:Assignment N C (gateTime j) g w Γ cut){h:ℕ}
  (u:Ruling.Tuned.Agreement g w Γ h)(hh:Span72 h)
  (hn:264940000000000000=Γ.card)(loss:ℚ)
  (hl:(mkFrame M e i j).trim≤loss)
  (hw:TagShadow N C (gateTime j) (304/100)→ceilingFee (mkFrame M e i j)≤loss):
  ((pointsOnly Γ cut).card+(drops N C i Γ cut).card+((divisors Γ cut).card:ℚ)+jobs N C i Γ cut)/scale ≤
   paid (mkFrame M e i j)+loss:=by
 let d:=mkFrame M e i j
 have hd:d.safe limit:=hs
 have hwin:=pay_interval s hs ok
 have hs₀:median<value i.stop:=by
  have h₀:=hd.2.2.1
  change mid<value i.stop at h₀
  exact lt_of_eq_of_lt (by norm_num[median,mid,value,rat]) h₀
 have hsg:value i.stop<gateTime j:=hwin.order
 have hgd:gateTime j<d.mass:=hd.2.2.2.2.1
 have hμ:d.mass<value M:=Frame.mass_upper hs
 have h₀:house*d.slope^3/(lastAt*beginAt*median*gateTime j)≤d.j*scale:=by
  have hx:lastAt=Settlement.last:=by norm_num[lastAt,Settlement.last]
  have hy:beginAt=Settlement.start:=by norm_num[beginAt,Settlement.start,value,rat]
  have hz:median=Settlement.mid:=by norm_num[median,Settlement.mid,value,rat]
  rw[hx,hy,hz]
  exact Frame.points_allow hd
 have h₁:2*(house*d.slope^2*710000000/(gateTime j-lastAt))≤d.j*scale:=by
  rw[show lastAt=Settlement.last by norm_num[lastAt,Settlement.last]]
  exact Frame.curves_allow hd
 have hx:=(sel.keep hs₀).mixed_bill s.survey hsg h₀ h₁ hgd hμ
  (p₁:=d.firstPay) (by
   change d.firstPay*scale≤d.j*scale*((d.mass-d.gate)/d.mass)
   unfold Frame.firstPay
   exact le_of_eq (by ring)) (Frame.blend_first hd)
 obtain⟨hₐ,hb,hc⟩:=Frame.reserve_allow hd
 have hy:=sel.quick_bill s.survey hsg.le
  (fun _ hP ha _ ht hz=>hP.others s.survey hwin u hh ht hz ha)
  hgd hμ hₐ hb hc (w:=d.secondPay) (by
   change d.secondPay≤d.reserve*((d.mass-d.gate)/(d.mass-d.stop))
   unfold Frame.secondPay
   exact le_of_eq (by ring)) (Frame.blend_second hd)
 have hz:=divisor_total s.survey s.bounded sel u hh hn hd.2.1 d hd.2.2.2.2.2.1 loss hl hw
 rw[div_le_iff₀ Frame.scale_pos] at hz ⊢
 change ((pointsOnly Γ cut).card:ℚ)+jobs N C i Γ cut+d.firstPay*scale*loadFour Γ cut d.slope ≤
  d.j*d.blend 0*scale at hx
 change ((drops N C i Γ cut).card:ℚ)+d.secondPay*scale*loadFour Γ cut d.slope ≤
  d.reserve*d.blend d.stop*scale at hy
 change ((divisors Γ cut).card:ℚ)≤(d.pay*loadFour Γ cut d.slope+loss)*scale at hz
 change _≤(paid d+loss)*scale
 unfold paid
 unfold Frame.pay at hz
 linarith only[hx,hy,hz]
end
section
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:Layers (value M)}
variable{g:Decoders}{w₀:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R
variable{τ:ℚ}{z₀:K}{J:Ideal R}
variable{ls:List Bin}{limit:ℕ}
section
variable{i j:Bin}{k f:ℕ}{p₁:Projection}{L:Layers (value M)}
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
local instance:Infinite (Generic 1):=Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective

theorem clock_control(s:Selection N G C E L f ls i j)
  (hp:p₁=firstProjection∨p₁=secondProjection)
  (hF:Focus N p₁.π fourSlots (rest p₁.o Atlas71.Physical.Revised.limits) (unitC C) 4 L)
  (I₀:Finset (Ideal R))(u ℓ:Ideal R→ℚ)
  (hn:∀a∈I₀,Pick N C (gateTime j) a∧independent p₁.e a∧rankKid a≤1)
  (hq:∀a∈I₀, ∀t:ℚ,Site N p₁.π p₁.D (unitC C) p₁.W 4 (p₁.image a)
   (baseTime beginAt (value 170000) (rankKid a)) (u a) (rankKid a) (childFloor t beginAt (value j.gap) (ℓ a)))
  (hh:∀a∈I₀,0≤ℓ a∧ℓ a≤value (i.stop-215000)):
  (∑a∈I₀,share (value 170000) (rankKid a) (ℓ a) (u a))<rat 200 i.hi:=by
 obtain⟨hg,hc,h₁,h₂⟩:=clock_range s.located.valid'
 have hmon:value (i.stop-215000)≤value (j.stop-215000):=
  Dual.val_le.mpr (Nat.sub_le_sub_right s.located.stop _)
 have hw:p₁.PaidClock N C L beginAt (value j.gap) (value (j.stop-215000)) (value 170000)
   (∑a∈I₀,share (value 170000) (rankKid a) (ℓ a) (u a)):=by
  let pay:p₁.ClockSites N C beginAt (value j.gap) (value (j.stop-215000)) (value 170000):=
   ⟨Ideal R,I₀,id,rankKid,u,ℓ,hF.clock,hg,hc,(h₁.trans h₂),(Dual.val_nn _),
    (fun a ha b hb h=>(hn a ha).1.antichain (hn b hb).1
     (p₁.compare (hn a ha).1.prime (hn a ha).2.1 (hn b hb).1.prime (hn b hb).2.1 h)),
    hq,fun a ha=>(hn a ha).2.2,fun a ha=>(hh a ha).1,fun a ha=>(hh a ha).2.trans hmon⟩
  exact Projection.ClockSites.actual p₁ pay
 by_contra! hu
 apply s.located.upper
 have hw':=hw.weaken hg hc hu
 rcases hp with rfl|rfl
 · exact Or.inl hw'
 exact Or.inr hw'

theorem span_stop(ht:median<value i.stop):median-beginAt≤value (i.stop-215000):=by
 have hc:215000≤ i.stop:=Dual.val_le.mp (begin_lt.trans ht).le
 refine(sub_le_sub ht.le le_rfl).trans ?_
 unfold beginAt value rat
 rw[Nat.cast_sub hc,sub_div]

theorem side_receipt(s:Selection N G C E L f ls i j)
  (ht:median<value i.stop)(hp:p₁=firstProjection∨p₁=secondProjection)
  (hF:Focus N p₁.π fourSlots (rest p₁.o Atlas71.Physical.Revised.limits) (unitC C) 4 L)
  (hs:∀a∈A₀,Side N C j p₁ a):
  (∑a∈A₀,sideRent p₁ E a)<rat 200 i.hi:=by
 have he (a) (ha:a∈A₀):rankKid a=1:=by rw[rankKid,(hs a ha).size]
 have hc:=clock_control s hp hF A₀ (sideCost p₁ E) (fun _=>median-beginAt)
  (fun a ha=>⟨(hs a ha).pick,(hs a ha).free,(he a ha).le⟩)
  (fun a ha t=>by rw[he a ha];exact(hs a ha).site s.survey.weights s.survey.scale t)
  (fun _ _=>⟨sub_nonneg.mpr begin_lt.le,span_stop ht⟩)
 apply lt_of_eq_of_lt _ hc
 apply sum_congr rfl
 intro a ha
 rw[he a ha]
 rfl

theorem side_total(s:Selection N G C E L f ls i j)
  (ht:median<value i.stop)(hp:p₁=firstProjection∨p₁=secondProjection)
  (hF:Focus N p₁.π fourSlots (rest p₁.o Atlas71.Physical.Revised.limits) (unitC C) 4 L)
  (hs:∀a∈A₀,Side N C j p₁ a):
  (∑a∈A₀,edgeCost p₁.u a 1)≤rat 200 i.hi*(4*p₁.β*Dual.V*E^2)/(median-beginAt):=by
 have hh:=(side_receipt s ht hp hF hs).le
 simp only[sideRent,sideCost,←mul_sum,←sum_div,←mul_div_assoc] at hh
 have hu:=(div_le_iff₀ (mul_pos (mul_pos (mul_pos (by norm_num) p₁.β_pos) Dual.V_pos)
  (pow_pos s.survey.scale.large _))).mp hh
 rw[mul_comm] at hu
 exact(le_div_iff₀ (sub_pos.mpr begin_lt)).mpr hu

theorem Regular.joined(reg:Regular N C i j g w₀ Γ Δ cut)(s:Selection N G C E L f ls i j)
  (hs:∀a∈A₀,Side N C j firstProjection a)(hn:∀a∈A₀, ¬ Surface a):
  reg.children.due firstProjection E+(∑a∈A₀,sideRent firstProjection E a)<rat 200 i.hi:=by
 let J₀:=kids Δ cut
 let R₀:=J₀ ∪ A₀
 let ℓ (a:Ideal R):=if a∈A₀ then median-beginAt else reg.children.hours a
 let y (a:Ideal R):=if a∈A₀ then sideCost firstProjection E a else firstProjection.cost E a (rankKid a)
 have he (a) (ha:a∈A₀):rankKid a=1:=by rw[rankKid,(hs a ha).size]
 have hdis:Disjoint J₀ A₀:=by
  apply Finset.disjoint_left.mpr
  intro a ha hx
  have h:=(reg.kid ha).2.2.2
  rw[he a hx] at h
  exact hn a hx ((h.resolve_left (by omega)).2)
 have hq (a) (ha:a∈R₀):Pick N C (gateTime j) a∧independent firstProjection.e a∧rankKid a≤1:=by
  rcases mem_union.mp ha with h|h
  · have hh:=(reg.kid h).2.2.2
    exact⟨(reg.kid h).1,firstProjection.child_ind hh,hh.small⟩
  exact⟨(hs a h).pick,(hs a h).free,(he a h).le⟩
 have hℓ (a) (ha:a∈R₀):0≤ℓ a∧ℓ a≤value (i.stop-215000):=by
  unfold ℓ
  split<;>rename_i h
  · exact⟨sub_nonneg.mpr begin_lt.le,span_stop reg.time⟩
  have ht:=(mem_union.mp ha).resolve_right h
  exact⟨reg.children.nonneg a ht,reg.children.stop a ht⟩
 have hh:=clock_control s (p₁:=firstProjection) (Or.inl rfl) s.survey.left R₀ y ℓ hq (by
  intro a ha t
  by_cases h:a∈A₀
  · simp only[ℓ,y,if_pos h,he a h]
    exact(hs a h).site s.survey.weights s.survey.scale t
  simp only[ℓ,y,if_neg h]
  have ht:=(mem_union.mp ha).resolve_right h
  exact firstProjection.site_child s.survey.weights s.survey.scale (reg.kid ht).2.2.2
   (reg.children.later a ht) t) hℓ
 apply lt_of_eq_of_lt _ hh
 rw[show R₀=J₀ ∪ A₀ from rfl,sum_union hdis]
 congr 1
 · unfold Auction.Children.due
   apply sum_congr (show reg.children.nodes=J₀ from rfl)
   intro a ha
   have hn:=Finset.disjoint_left.mp hdis ha
   simp only[ℓ,y,if_neg hn]
   rfl
 apply sum_congr rfl
 intro a ha
 simp only[ℓ,y,if_pos ha,he a ha]
 rfl
end
section
variable{i j:Bin}{k f h e:ℕ}{L:Layers (value M)}{I₀:Finset (Ideal R)}{box:Ideal R→Finset K}
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
def supplement(I₀:Finset (Ideal R)):=I₀.filter includeSide
structure Irregular(N:Net Ω (Fin 5)) (C:ℕ) (j:Bin) (I₀:Finset (Ideal R)):Prop where
 pick:∀J∈I₀,Pick N C (gateTime j) J
 dimP:∀J∈I₀,dim J=2
 non:∀J∈I₀, ¬ Surface J
namespace Irregular
variable(q₀:Irregular N C j I₀)
include q₀
theorem left(h:J∈supplement I₀):Side N C j firstProjection J:=by
 obtain⟨h,hs,hv,ht⟩:=mem_filter.mp h
 exact side_left (q₀.pick J h) (q₀.dimP J h) hs ht
theorem right(h:J∈supplement I₀):Side N C j secondProjection J:=by
 obtain⟨h,hs,hv,ht⟩:=mem_filter.mp h
 exact side_right (q₀.pick J h) (q₀.dimP J h) hv ht
theorem late(sd:median<gateTime j)(h:J∈I₀):Late N C (gateTime j) J 2 median:=by
 have he:=(q₀.pick J h).late sd (q₀.dimP J h).le
 rwa[q₀.dimP J h] at he
theorem toll(s:Selection N G C ((e:ℚ)/1000) L f ls i j)
  (hd:(Settlement.mkFrame M e i j).safe limit)(ok:checkList ls M e=true)
  (pk:Ruling.Tuned.Agreement g w₀ Γ h)(ht:Span72 h)(hn:264940000000000000=Γ.card)
  (hs:∀J∈I₀,box J⊆Γ)(hz:∀J∈I₀,On g w₀ J (box J)):
  (∑J∈I₀,((box J).card:ℚ)) ≤
   ((∑i'∈supplement I₀,sideRent firstProjection ((e:ℚ)/1000) i') +
    (Settlement.mkFrame M e i j).irregular)*Settlement.scale:=by
 let D:=Settlement.mkFrame M e i j
 have hc:=envelope s hd ok
 have hdt:D.safe limit:=hd
 have h₀:median=Settlement.mid:=by norm_num[median,value,rat,Settlement.mid]
 have h₁:beginAt=Settlement.start:=by norm_num[beginAt,value,rat,Settlement.start]
 have h₂:firstProjection.β=Settlement.B:=by norm_num[firstProjection,Projection.β,Settlement.B]
 have h₃:secondProjection.β=Settlement.A:=by norm_num[secondProjection,Projection.β,Settlement.A]
 have h₄:median<value i.stop:=lt_of_eq_of_lt h₀ hd.2.2.1
 have h₅:median<gateTime j:=h₄.trans (Settlement.Frame.ordered hd).2.2.1
 have hx:(∑i∈supplement I₀,edgeCost S i 1)≤D.left:=by
  have hu:=side_total (A₀:=supplement I₀) (p₁:=firstProjection) s h₄ (Or.inl rfl)
   s.survey.left (fun _ h=>q₀.left h)
  rw[h₀,h₁,h₂,←mul_assoc,←mul_assoc,←mul_assoc] at hu
  exact hu
 have hy:(∑i∈supplement I₀,edgeCost T i 1)≤D.right:=by
  have hu:=side_total (A₀:=supplement I₀) (p₁:=secondProjection) s h₄ (Or.inr rfl)
   s.survey.right (fun _ h=>q₀.right h)
  rw[h₀,h₁,h₃,←mul_assoc,←mul_assoc,←mul_assoc] at hu
  exact hu
 have he:(∑J∈I₀,area5 J 2)≤D.surfaces:=
  surface_limit s.survey hd (Settlement.Frame.mass_upper hd) (fun _ h=>q₀.late h₅ h)
 obtain⟨_,_,_,_,_,_,hl,hr,_⟩:=hdt
 have hs' (J) (hJ:J∈I₀) (hi:includeSide J):J∈supplement I₀:=mem_filter.mpr ⟨hJ,hi⟩
 have hh:(∑J∈I₀,((box J).card:ℚ))≤ ∑J∈I₀,budgetSide D J:=by
  apply sum_le_sum
  intro a ha
  apply surplus (q₀.pick a ha).prime (q₀.dimP a ha) pk ht hn (hs a ha) (hz a ha) (q₀.non a ha)
   ((single_le_sum (f:=fun J=>area5 J 2) (fun _ _=>area5_nn ..) ha).trans he) hc
  · exact fun h=>(single_le_sum (f:=fun J=>edgeCost S J 1)
     (fun _ hj=>edge_nn S_good (q₀.left hj).size) (hs' a ha h)).trans (hx.trans hl)
  exact fun h=>(single_le_sum (f:=fun J=>edgeCost T J 1)
    (fun _ hj=>edge_nn T_good (q₀.right hj).size) (hs' a ha h)).trans (hy.trans hr)
 have hy':=mul_le_mul_of_nonneg_left he (show 0≤D.rate from
  (show(0:ℚ)≤14175 by norm_num).trans (le_max_left ..))
 let coeff:=(Settlement.mid-Settlement.start)*Settlement.scale/(4*Settlement.B*Settlement.V*D.slope^2)
 have hpay:(∑a∈supplement I₀,sideRent firstProjection D.slope a)*Settlement.scale =
   coeff * ∑a∈supplement I₀,edgeCost S a 1:=by
  simp only[sideRent,sideCost,←mul_sum,←sum_div,h₀,h₁,h₂]
  change (Settlement.mid-Settlement.start)*((∑a∈supplement I₀,edgeCost S a 1)/
   (4*Settlement.B*Settlement.V*D.slope^2))*Settlement.scale=_
  unfold coeff;ring
 have hnon:0≤ ∑a∈supplement I₀,edgeCost S a 1:=
  sum_nonneg fun a ha=>edge_nn S_good (q₀.left ha).size
 have hex:(14860000000-coeff)*(∑a∈supplement I₀,edgeCost S a 1)≤D.extra:=
  mul_le_mul (le_max_right ..) hx hnon (le_max_left ..)
 simp only[budgetSide,sum_add_distrib,←sum_filter,bothFees,←mul_sum] at hh
 change _≤((∑a∈supplement I₀,sideRent firstProjection D.slope a)+D.irregular)*Settlement.scale
 rw[add_mul,hpay,Settlement.Frame.irregular,div_mul_cancel₀ _ Settlement.Frame.scale_pos.ne']
 unfold supplement at *
 linarith only[hh,hy',hex,hy]
end Irregular

def spill(Γ:Finset K)(cut:K→Ideal R)(E:ℚ):=
 ∑a∈supplement ((failsSurface Γ cut).image cut),sideRent firstProjection E a

theorem Assignment.irregular(sel:Assignment N C (gateTime j) g w₀ Γ cut):
  Irregular N C j ((failsSurface Γ cut).image cut):=by
 have hh (P) (hP:P∈(failsSurface Γ cut).image cut):
   Pick N C (gateTime j) P∧dim P=2∧ ¬Surface P:=by
  obtain⟨z,hz,rfl⟩:=mem_image.mp hP
  obtain⟨hz,hd,hb⟩:=mem_filter.mp hz
  exact⟨sel.has z hz,hd,hb⟩
 exact⟨fun i h=>(hh i h).1,fun i h=>(hh i h).2.1,fun i h=>(hh i h).2.2⟩

theorem Assignment.surfaces(sel:Assignment N C (gateTime j) g w₀ Γ cut)
  (s:Selection N G C ((e:ℚ)/1000) L f ls i j)
  (hd:(Settlement.mkFrame M e i j).safe limit)(ok:checkList ls M e=true)
  (pk:Ruling.Tuned.Agreement g w₀ Γ h)(ht:Span72 h)(hn:264940000000000000=Γ.card):
  ((failsSurface Γ cut).card:ℚ) ≤
   (spill Γ cut (e/1000)+(Settlement.mkFrame M e i j).irregular)*Settlement.scale:=by
 let B₀:=failsSurface Γ cut
 have hs:B₀⊆Γ:=Finset.filter_subset ..
 rw[←fiber_sum (I₀:=B₀.image cut) B₀ cut (fun i hi=>mem_image_of_mem _ hi)]
 exact sel.irregular.toll s hd ok pk ht hn (fun _ _ _ hz=>hs (fiber_mem.mp hz).1)
  (fun _ _=>sel.fiber_on hs)

theorem Regular.net_credit(reg:Regular N C i j g w₀ Γ Δ cut)
  (s:Selection N G C E L f ls i j):
  0≤ spill Γ cut E∧reg.children.due firstProjection E+spill Γ cut E<rat 200 i.hi:=by
 have h:=reg.toAssignment.irregular
 exact⟨sum_nonneg (fun _ hx=>(h.left hx).rent_nn s.survey.scale.large),
  reg.joined s (fun _ hx=>h.left hx) (fun a hx=>h.non a (mem_filter.mp hx).1)⟩
end
end
end Iris71.Certificate.Corridor.Section
end
namespace Iris71.Geo.Radial.Quintic.Catalog.Low
set_option backward.isDefEq.respectTransparency false
open Atlas71.Physical.Mixed.Numeric
set_option maxHeartbeats 8000000
set_option maxRecDepth 44000
def b256:Book:=⟨Grid.Low.plan256,x88021_64486,4817,2091702233,1,900,1038,0,121,785,613454255594694595940557515229416,443663901883923216,350356770763895032719674730⟩
theorem c256:b256.Checked:=⟨valid88021_64486,Grid.Low.audit256.audit,drift0,tail88021,by decide+kernel⟩
def b257:Book:=⟨Grid.Low.plan257,x88021_64486,4817,2091702233,1,900,1038,0,121,785,582257112163039076031075315938832,443663901883923216,303406265364452421743156000⟩
theorem c257:b257.Checked:=⟨valid88021_64486,Grid.Low.audit257.audit,drift1,tail88021,by decide+kernel⟩
def b258:Book:=⟨Grid.Low.plan258,x88021_64486,4817,2091702233,1,900,1038,0,121,785,551059968731383556121593116648248,443663901883923216,274929537211617654304258872⟩
theorem c258:b258.Checked:=⟨valid88021_64486,Grid.Low.audit258.audit,drift2,tail88021,by decide+kernel⟩
def b259:Book:=⟨Grid.Low.plan259,x88021_64486,4817,2091702233,1,900,1038,0,121,785,541173615350185891281533717837664,443663901883923216,277218321150149210153288512⟩
theorem c259:b259.Checked:=⟨valid88021_64486,Grid.Low.audit259.audit,drift3,tail88021,by decide+kernel⟩
def b260:Book:=⟨Grid.Low.plan260,x88021_64486,4817,2091702233,1,900,1038,0,121,785,531287261968988226441474319027080,443663901883923216,261829204724793744741931248⟩
theorem c260:b260.Checked:=⟨valid88021_64486,Grid.Low.audit260.audit,drift4,tail88021,by decide+kernel⟩
def b261:Book:=⟨Grid.Low.plan261,x88021_64486,4817,2091702233,1,900,1038,0,121,785,521400908587790561601414920216496,443663901883923216,249557243449587706008866476⟩
theorem c261:b261.Checked:=⟨valid88021_64486,Grid.Low.audit261.audit,drift5,tail88021,by decide+kernel⟩
def b262:Book:=⟨Grid.Low.plan262,x88021_64486,4817,2091702233,1,900,1038,0,121,785,511514555206592896761355521405912,443663901883923216,242852053698980081782991640⟩
theorem c262:b262.Checked:=⟨valid88021_64486,Grid.Low.audit262.audit,drift6,tail88021,by decide+kernel⟩
def b263:Book:=⟨Grid.Low.plan263,x88021_64486,4817,2091702233,1,900,1038,0,121,785,504292050581702463804973972655328,443663901883923216,252980230497212561780451072⟩
theorem c263:b263.Checked:=⟨valid88021_64486,Grid.Low.audit263.audit,drift7,tail88021,by decide+kernel⟩
def b264:Book:=⟨Grid.Low.plan264,x88021_64486,4817,2091702233,1,900,1038,0,121,785,497069545956812030848592423904744,443663901883923216,263346396602395461164266944⟩
theorem c264:b264.Checked:=⟨valid88021_64486,Grid.Low.audit264.audit,drift8,tail88021,by decide+kernel⟩
def b265:Book:=⟨Grid.Low.plan265,x88021_64486,4817,2091702233,1,900,1038,0,121,785,489847041331921597892210875154160,443663901883923216,287016720982334805564687168⟩
theorem c265:b265.Checked:=⟨valid88021_64486,Grid.Low.audit265.audit,drift9,tail88021,by decide+kernel⟩
def b266:Book:=⟨Grid.Low.plan266,x88021_64486,4817,2091702233,1,900,1038,0,121,785,482624536707031164935829326403576,443663901883923216,297538723103296874410908770⟩
theorem c266:b266.Checked:=⟨valid88021_64486,Grid.Low.audit266.audit,drift10,tail88021,by decide+kernel⟩
def b267:Book:=⟨Grid.Low.plan267,x88021_64486,4817,2091702233,1,900,1038,0,121,785,446099695762761181258991426992992,443663901883923216,263806400598183464940347472⟩
theorem c267:b267.Checked:=⟨valid88021_64486,Grid.Low.audit267.audit,drift11,tail88021,by decide+kernel⟩
def b268:Book:=⟨Grid.Low.plan268,x88021_64486,4817,2091702233,1,900,1038,0,121,785,409574854818491197582153527582408,443663901883923216,232385855679398260634268960⟩
theorem c268:b268.Checked:=⟨valid88021_64486,Grid.Low.audit268.audit,drift12,tail88021,by decide+kernel⟩
def b269:Book:=⟨Grid.Low.plan269,x88021_64486,4817,2091702233,1,900,1038,0,121,785,373050013874221213905315628171824,443663901883923216,198691913345371804709480820⟩
theorem c269:b269.Checked:=⟨valid88021_64486,Grid.Low.audit269.audit,drift13,tail88021,by decide+kernel⟩
def b270:Book:=⟨Grid.Low.plan270,x88021_64486,4817,2091702233,1,900,1038,0,121,785,336525172929951230228477728761240,443663901883923216,174454720756508095928044520⟩
theorem c270:b270.Checked:=⟨valid88021_64486,Grid.Low.audit270.audit,drift14,tail88021,by decide+kernel⟩
def b271:Book:=⟨Grid.Low.plan271,x88021_64486,4817,2091702233,1,900,1038,0,121,785,321311122036139101621062629830656,443663901883923216,172457753407278766146754560⟩
theorem c271:b271.Checked:=⟨valid88021_64486,Grid.Low.audit271.audit,drift15,tail88021,by decide+kernel⟩
def b272:Book:=⟨Grid.Low.plan272,x88021_64486,4817,2091702233,1,900,1038,0,121,785,306097071142326973013647530900072,443663901883923216,168413428295345480866034976⟩
theorem c272:b272.Checked:=⟨valid88021_64486,Grid.Low.audit272.audit,drift16,tail88021,by decide+kernel⟩
def b273:Book:=⟨Grid.Low.plan273,x88021_64486,4817,2091702233,1,900,1038,0,121,785,290883020248514844406232431969488,443663901883923216,168313478180748670597438080⟩
theorem c273:b273.Checked:=⟨valid88021_64486,Grid.Low.audit273.audit,drift17,tail88021,by decide+kernel⟩
def b274:Book:=⟨Grid.Low.plan274,x88021_64486,4817,2091702233,1,900,1038,0,121,785,275668969354702715798817333038904,443663901883923216,166329647704932435231387264⟩
theorem c274:b274.Checked:=⟨valid88021_64486,Grid.Low.audit274.audit,drift18,tail88021,by decide+kernel⟩
def b275:Book:=⟨Grid.Low.plan275,x88021_64486,4817,2091702233,1,900,1038,0,121,785,245260563246982428538888492067676,443663901883923216,165556153668631348541949888⟩
theorem c275:b275.Checked:=⟨valid88021_64486,Grid.Low.audit275.audit,drift19,tail88021,by decide+kernel⟩
def b276:Book:=⟨Grid.Low.plan276,x88021_64486,4817,2091702233,1,900,1038,0,121,785,236292071077972877020261190045508,443663901883923216,184901064305613158048172992⟩
theorem c276:b276.Checked:=⟨valid88021_64486,Grid.Low.audit276.audit,drift20,tail88021,by decide+kernel⟩
def b277:Book:=⟨Grid.Low.plan277,x88021_64486,4817,2091702233,1,900,1038,0,121,785,227579377225818485423576167392000,443663901883923216,194236789164147022304358400⟩
theorem c277:b277.Checked:=⟨valid88021_64486,Grid.Low.audit277.audit,drift21,tail88021,by decide+kernel⟩
def b278:Book:=⟨Grid.Low.plan278,x88021_64486,4817,2091702233,1,900,1038,0,121,785,211210325742339516753291749928732,443663901883923216,221824007199927564371240448⟩
theorem c278:b278.Checked:=⟨valid88021_64486,Grid.Low.audit278.audit,drift22,tail88021,by decide+kernel⟩
def b279:Book:=⟨Grid.Low.plan279,x88021_64486,4817,2091702233,1,900,1038,0,121,785,198866109484215930841585287992856,443663901883923216,266094031059164039689214976⟩
theorem c279:b279.Checked:=⟨valid88021_64486,Grid.Low.audit279.audit,drift23,tail88021,by decide+kernel⟩
def b280:Book:=⟨Grid.Low.plan280,x88021_64486,4817,2091702233,1,900,1038,0,121,785,188675604396528169552798386749172,443663901883923216,285972563538886345711011200⟩
theorem c280:b280.Checked:=⟨valid88021_64486,Grid.Low.audit280.audit,drift24,tail88021,by decide+kernel⟩
def b281:Book:=⟨Grid.Low.plan281,x88021_64486,4817,2091702233,1,900,1038,0,121,785,179666460460512015943536054029952,443663901883923216,302575232654398526646198648⟩
theorem c281:b281.Checked:=⟨valid88021_64486,Grid.Low.audit281.audit,drift25,tail88021,by decide+kernel⟩
def b282:Book:=⟨Grid.Low.plan282,x88021_64486,4817,2091702233,1,900,1038,0,121,785,187635310810500196895103798397560,443663901883923216,315648731028786954218151888⟩
theorem c282:b282.Checked:=⟨valid88021_64486,Grid.Low.audit282.audit,drift26,tail88021,by decide+kernel⟩
def b283:Book:=⟨Grid.Low.plan283,x88021_64486,4817,2091702233,1,900,1038,0,121,785,201054957427739479960791220565412,443663901883923216,327668933324331577179817704⟩
theorem c283:b283.Checked:=⟨valid88021_64486,Grid.Low.audit283.audit,drift27,tail88021,by decide+kernel⟩
def b284:Book:=⟨Grid.Low.plan284,x88021_64486,4817,2091702233,1,900,1038,0,121,785,199085320901662295971008269645676,443663901883923216,344443367170596248015244672⟩
theorem c284:b284.Checked:=⟨valid88021_64486,Grid.Low.audit284.audit,drift28,tail88021,by decide+kernel⟩
def b285:Book:=⟨Grid.Low.plan285,x88021_64486,4817,2091702233,1,900,1038,0,121,785,192603186579847629940082463381072,443663901883923216,367407294631083173957944320⟩
theorem c285:b285.Checked:=⟨valid88021_64486,Grid.Low.audit285.audit,drift29,tail88021,by decide+kernel⟩
def b286:Book:=⟨Grid.Low.plan286,x88021_64486,4817,2091702233,1,900,1038,0,121,785,188984478298641131411644653018660,443663901883923216,387919829762074424574849024⟩
theorem c286:b286.Checked:=⟨valid88021_64486,Grid.Low.audit286.audit,drift30,tail88021,by decide+kernel⟩
def b287:Book:=⟨Grid.Low.plan287,x88021_64486,4817,2091702233,1,900,1038,0,121,785,192370959706772876545436677013040,443663901883923216,398726672116462408797060096⟩
theorem c287:b287.Checked:=⟨valid88021_64486,Grid.Low.audit287.audit,drift31,tail88021,by decide+kernel⟩
def b288:Book:=⟨Grid.Low.plan288,x88021_64486,4817,2091702233,1,900,1038,0,121,785,194110630145056664632102360565064,443663901883923216,400014883132112234338650144⟩
theorem c288:b288.Checked:=⟨valid88021_64486,Grid.Low.audit288.audit,drift32,tail88021,by decide+kernel⟩
def b289:Book:=⟨Grid.Low.plan289,x88021_64486,4817,2091702233,1,900,1038,0,121,785,195878226084760853214579878005644,443663901883923216,403597553669885496538754784⟩
theorem c289:b289.Checked:=⟨valid88021_64486,Grid.Low.audit289.audit,drift33,tail88021,by decide+kernel⟩
def b290:Book:=⟨Grid.Low.plan290,x88021_64486,4817,2091702233,1,900,1038,0,121,785,197671743202923577745088224308224,443663901883923216,406597047325654182893071704⟩
theorem c290:b290.Checked:=⟨valid88021_64486,Grid.Low.audit290.audit,drift34,tail88021,by decide+kernel⟩
def b291:Book:=⟨Grid.Low.plan291,x88021_64486,4817,2091702233,1,900,1038,0,121,785,198577646227662332575351001846400,443663901883923216,408471910563047030134151040⟩
theorem c291:b291.Checked:=⟨valid88021_64486,Grid.Low.audit291.audit,drift35,tail88021,by decide+kernel⟩
def b292:Book:=⟨Grid.Low.plan292,x88021_64486,4817,2091702233,1,900,1038,0,121,785,198663909076314649012291734523752,443663901883923216,413237844448476441983309952⟩
theorem c292:b292.Checked:=⟨valid88021_64486,Grid.Low.audit292.audit,drift36,tail88021,by decide+kernel⟩
def b293:Book:=⟨Grid.Low.plan293,x88021_64486,4817,2091702233,1,900,1038,0,121,785,198762740743977786809559594847560,443663901883923216,407942100683170803260550000⟩
theorem c293:b293.Checked:=⟨valid88021_64486,Grid.Low.audit293.audit,drift37,tail88021,by decide+kernel⟩
def b294:Book:=⟨Grid.Low.plan294,x88021_64486,4817,2091702233,1,900,1038,0,121,785,198872209699447848961658905861812,443663901883923216,405242526164594989677000000⟩
theorem c294:b294.Checked:=⟨valid88021_64486,Grid.Low.audit294.audit,drift38,tail88021,by decide+kernel⟩
def b295:Book:=⟨Grid.Low.plan295,x88021_64486,4817,2091702233,1,900,1038,0,121,785,198992734391309937876838092587844,443663901883923216,403419768826728495617933248⟩
theorem c295:b295.Checked:=⟨valid88021_64486,Grid.Low.audit295.audit,drift39,tail88021,by decide+kernel⟩
def b296:Book:=⟨Grid.Low.plan296,x88021_64486,4817,2091702233,1,900,1038,0,121,785,199124735224572517723788505388016,443663901883923216,406616685311144247240281400⟩
theorem c296:b296.Checked:=⟨valid88021_64486,Grid.Low.audit296.audit,drift40,tail88021,by decide+kernel⟩
def b297:Book:=⟨Grid.Low.plan297,x88021_64486,4817,2091702233,1,900,1038,0,121,785,199266344235763938495704337848088,443663901883923216,405231210659083161750797568⟩
theorem c297:b297.Checked:=⟨valid88021_64486,Grid.Low.audit297.audit,drift41,tail88021,by decide+kernel⟩
def b298:Book:=⟨Grid.Low.plan298,x88021_64486,4817,2091702233,1,900,1038,0,121,785,199418011626488048360287602916536,443663901883923216,402301771704703494007170624⟩
theorem c298:b298.Checked:=⟨valid88021_64486,Grid.Low.audit298.audit,drift42,tail88021,by decide+kernel⟩
def b299:Book:=⟨Grid.Low.plan299,x88021_64486,4817,2091702233,1,900,1038,0,121,785,199579430689749892497899527910448,443663901883923216,399452071322588519792396160⟩
theorem c299:b299.Checked:=⟨valid88021_64486,Grid.Low.audit299.audit,drift43,tail88021,by decide+kernel⟩
def b300:Book:=⟨Grid.Low.plan300,x88021_64486,4817,2091702233,1,900,1038,0,121,1050,199751060423745073443792438490680,443663901883923216,399285895574611003722487920⟩
theorem c300:b300.Checked:=⟨valid88021_64486,Grid.Low.audit300.audit,drift44,tail88021,by decide+kernel⟩
def b301:Book:=⟨Grid.Low.plan301,x88021_64486,4817,2091702233,1,900,1038,0,121,1050,203266581256614409825431929722620,443663901883923216,403130301701968536073435008⟩
theorem c301:b301.Checked:=⟨valid88021_64486,Grid.Low.audit301.audit,drift45,tail88021,by decide+kernel⟩
theorem col0_2:Column 1038 1211 0 121 785 1050 1 900:=
 ⟨(Row.extend 28 (Row.extend 11 (Row.extend 5 (Row.extend 2 (Row.extend 1 (Row.single c256) (Row.single c257)) (Row.extend 3 (Row.single c258) (Row.extend 4 (Row.single c259) (Row.single c260)))) (Row.extend 8 (Row.extend 6 (Row.single c261) (Row.extend 7 (Row.single c262) (Row.single c263))) (Row.extend 9 (Row.single c264) (Row.extend 10 (Row.single c265) (Row.single c266))))) (Row.extend 16 (Row.extend 13 (Row.extend 12 (Row.single c267) (Row.single c268)) (Row.extend 14 (Row.single c269) (Row.extend 15 (Row.single c270) (Row.single c271)))) (Row.extend 20 (Row.extend 17 (Row.single c272) (Row.extend 18 (Row.single c273) (Row.single c274))) (Row.extend 22 (Row.single c275) (Row.extend 24 (Row.single c276) (Row.single c277)))))) (Row.extend 68 (Row.extend 48 (Row.extend 36 (Row.extend 32 (Row.single c278) (Row.single c279)) (Row.extend 40 (Row.single c280) (Row.extend 44 (Row.single c281) (Row.single c282)))) (Row.extend 60 (Row.extend 52 (Row.single c283) (Row.extend 56 (Row.single c284) (Row.single c285))) (Row.extend 64 (Row.single c286) (Row.extend 66 (Row.single c287) (Row.single c288))))) (Row.extend 74 (Row.extend 71 (Row.extend 70 (Row.single c289) (Row.single c290)) (Row.extend 72 (Row.single c291) (Row.extend 73 (Row.single c292) (Row.single c293)))) (Row.extend 77 (Row.extend 75 (Row.single c294) (Row.extend 76 (Row.single c295) (Row.single c296))) (Row.extend 78 (Row.single c297) (Row.extend 79 (Row.single c298) (Row.single c299))))))),
  (Row.extend 90 (Row.single c300) (Row.single c301))⟩
def b302:Book:=⟨Grid.Low.plan302,x75000_54946,4105,2019925433,901,3000,1038,0,121,830,265642368307605701249768818785984,233863991549338920,150818358697518717220933848⟩
theorem c302:b302.Checked:=⟨valid75000_54946,Grid.Low.audit302.audit,drift46,tail75000,by decide+kernel⟩
def b303:Book:=⟨Grid.Low.plan303,x75000_54946,4105,2019925433,901,3000,1038,0,121,830,252135600577974685264338202521318,233863991549338920,132331868560465317162460800⟩
theorem c303:b303.Checked:=⟨valid75000_54946,Grid.Low.audit303.audit,drift47,tail75000,by decide+kernel⟩
def b304:Book:=⟨Grid.Low.plan304,x75000_54946,4105,2019925433,901,3000,1038,0,121,830,238628291337976012888876848781002,233863991549338920,118793465038379622710890800⟩
theorem c304:b304.Checked:=⟨valid75000_54946,Grid.Low.audit304.audit,drift48,tail75000,by decide+kernel⟩
def b305:Book:=⟨Grid.Low.plan305,x75000_54946,4105,2019925433,901,3000,1038,0,121,830,234348860273209883027212817592336,233863991549338920,117989032177149403252932768⟩
theorem c305:b305.Checked:=⟨valid75000_54946,Grid.Low.audit305.audit,drift49,tail75000,by decide+kernel⟩
def b306:Book:=⟨Grid.Low.plan306,x75000_54946,4105,2019925433,901,3000,1038,0,121,830,230069970718811409555579523879320,233863991549338920,111246813923108661795121152⟩
theorem c306:b306.Checked:=⟨valid75000_54946,Grid.Low.audit306.audit,drift50,tail75000,by decide+kernel⟩
def b307:Book:=⟨Grid.Low.plan307,x75000_54946,4105,2019925433,901,3000,1038,0,121,830,225791081164412936083946230166304,233863991549338920,105573292072903000481788800⟩
theorem c307:b307.Checked:=⟨valid75000_54946,Grid.Low.audit307.audit,drift51,tail75000,by decide+kernel⟩
def b308:Book:=⟨Grid.Low.plan308,x75000_54946,4105,2019925433,901,3000,1038,0,121,830,221511650099646806222282198977638,233863991549338920,102336709966965703939606290⟩
theorem c308:b308.Checked:=⟨valid75000_54946,Grid.Low.audit308.audit,drift52,tail75000,by decide+kernel⟩
def b309:Book:=⟨Grid.Low.plan309,x75000_54946,4105,2019925433,901,3000,1038,0,121,830,218386177628356443516119728399122,233863991549338920,106707077774005328013528084⟩
theorem c309:b309.Checked:=⟨valid75000_54946,Grid.Low.audit309.audit,drift53,tail75000,by decide+kernel⟩
def b310:Book:=⟨Grid.Low.plan310,x75000_54946,4105,2019925433,901,3000,1038,0,121,830,215260705157066080809957257820606,233863991549338920,111433171096850244465961368⟩
theorem c310:b310.Checked:=⟨valid75000_54946,Grid.Low.audit310.audit,drift54,tail75000,by decide+kernel⟩
def b311:Book:=⟨Grid.Low.plan311,x75000_54946,4105,2019925433,901,3000,1038,0,121,830,212135232685775718103794787242090,233863991549338920,122513497453148756851466250⟩
theorem c311:b311.Checked:=⟨valid75000_54946,Grid.Low.audit311.audit,drift55,tail75000,by decide+kernel⟩
def b312:Book:=⟨Grid.Low.plan312,x75000_54946,4105,2019925433,901,3000,1038,0,121,830,209009760214485355397632316663574,233863991549338920,128397233335225163704370766⟩
theorem c312:b312.Checked:=⟨valid75000_54946,Grid.Low.audit312.audit,drift56,tail75000,by decide+kernel⟩
def b313:Book:=⟨Grid.Low.plan313,x75000_54946,4105,2019925433,901,3000,1038,0,121,830,193195616808270461491229316654258,233863991549338920,110606153607343057912336500⟩
theorem c313:b313.Checked:=⟨valid75000_54946,Grid.Low.audit313.audit,drift57,tail75000,by decide+kernel⟩
def b314:Book:=⟨Grid.Low.plan314,x75000_54946,4105,2019925433,901,3000,1038,0,121,830,177381473402055567584826316644942,233863991549338920,101111060190882598297557800⟩
theorem c314:b314.Checked:=⟨valid75000_54946,Grid.Low.audit314.audit,drift58,tail75000,by decide+kernel⟩
def b315:Book:=⟨Grid.Low.plan315,x75000_54946,4105,2019925433,901,3000,1038,0,121,830,161566788485473017288392579159976,233863991549338920,82416941341297186291894800⟩
theorem c315:b315.Checked:=⟨valid75000_54946,Grid.Low.audit315.audit,drift59,tail75000,by decide+kernel⟩
def b316:Book:=⟨Grid.Low.plan316,x75000_54946,4105,2019925433,901,3000,1038,0,121,830,145752645079258123381989579150660,233863991549338920,74949259781922418546661140⟩
theorem c316:b316.Checked:=⟨valid75000_54946,Grid.Low.audit316.audit,drift60,tail75000,by decide+kernel⟩
def b317:Book:=⟨Grid.Low.plan317,x75000_54946,4105,2019925433,901,3000,1038,0,121,830,132580656127661076986808961710978,233863991549338920,71060148566118842820049920⟩
theorem c317:b317.Checked:=⟨valid75000_54946,Grid.Low.audit317.audit,drift61,tail75000,by decide+kernel⟩
def b318:Book:=⟨Grid.Low.plan318,x75000_54946,4105,2019925433,901,3000,1038,0,121,830,119408667176064030591628344271296,233863991549338920,70865177238185979476892546⟩
theorem c318:b318.Checked:=⟨valid75000_54946,Grid.Low.audit318.audit,drift62,tail75000,by decide+kernel⟩
def b319:Book:=⟨Grid.Low.plan319,x75000_54946,4105,2019925433,901,3000,1038,0,121,830,106244628561792699364224830524596,233863991549338920,72630389951863629276649920⟩
theorem c319:b319.Checked:=⟨valid75000_54946,Grid.Low.audit319.audit,drift63,tail75000,by decide+kernel⟩
def b320:Book:=⟨Grid.Low.plan320,x75000_54946,4105,2019925433,901,3000,1038,0,121,830,98595140444998643058061373635956,233863991549338920,83367013746757978832144640⟩
theorem c320:b320.Checked:=⟨valid75000_54946,Grid.Low.audit320.audit,drift64,tail75000,by decide+kernel⟩
def b321:Book:=⟨Grid.Low.plan321,x75000_54946,4105,2019925433,901,3000,1038,0,121,830,91512037526551268237188379465892,233863991549338920,95650185976297895161995776⟩
theorem c321:b321.Checked:=⟨valid75000_54946,Grid.Low.audit321.audit,drift65,tail75000,by decide+kernel⟩
def b322:Book:=⟨Grid.Low.plan322,x75000_54946,4105,2019925433,901,3000,1038,0,121,830,86170221647538851816630591793828,233863991549338920,113524155173561664914453888⟩
theorem c322:b322.Checked:=⟨valid75000_54946,Grid.Low.audit322.audit,drift66,tail75000,by decide+kernel⟩
def b323:Book:=⟨Grid.Low.plan323,x75000_54946,4105,2019925433,901,3000,1038,0,121,830,77860549081838250703148041242432,233863991549338920,129644026550384031671938304⟩
theorem c323:b323.Checked:=⟨valid75000_54946,Grid.Low.audit323.audit,drift67,tail75000,by decide+kernel⟩
def b324:Book:=⟨Grid.Low.plan324,x75000_54946,4105,2019925433,901,3000,1038,0,121,830,87131758711792584836079593091504,233863991549338920,141540173630592262935434688⟩
theorem c324:b324.Checked:=⟨valid75000_54946,Grid.Low.audit324.audit,drift68,tail75000,by decide+kernel⟩
def b325:Book:=⟨Grid.Low.plan325,x75000_54946,4105,2019925433,901,3000,1038,0,121,830,83474365479157694960442072415566,233863991549338920,158311073742991565521667776⟩
theorem c325:b325.Checked:=⟨valid75000_54946,Grid.Low.audit325.audit,drift69,tail75000,by decide+kernel⟩
def b326:Book:=⟨Grid.Low.plan326,x75000_54946,4105,2019925433,901,3000,1038,0,121,830,81908538805836013171607007183696,233863991549338920,167473496627450694640133760⟩
theorem c326:b326.Checked:=⟨valid75000_54946,Grid.Low.audit326.audit,drift70,tail75000,by decide+kernel⟩
def b327:Book:=⟨Grid.Low.plan327,x75000_54946,4105,2019925433,901,3000,1038,0,121,830,83377466632168443228755278914984,233863991549338920,174743056506143152664352288⟩
theorem c327:b327.Checked:=⟨valid75000_54946,Grid.Low.audit327.audit,drift71,tail75000,by decide+kernel⟩
def b328:Book:=⟨Grid.Low.plan328,x75000_54946,4105,2019925433,901,3000,1038,0,121,830,84898657398070543421801539096488,233863991549338920,173217127561920726350016960⟩
theorem c328:b328.Checked:=⟨valid75000_54946,Grid.Low.audit328.audit,drift72,tail75000,by decide+kernel⟩
def b329:Book:=⟨Grid.Low.plan329,x75000_54946,4105,2019925433,901,3000,1038,0,121,830,86106922293526234266683443438728,233863991549338920,178204211644412519142543360⟩
theorem c329:b329.Checked:=⟨valid75000_54946,Grid.Low.audit329.audit,drift73,tail75000,by decide+kernel⟩
def b330:Book:=⟨Grid.Low.plan330,x75000_54946,4105,2019925433,901,3000,1038,0,121,830,86198112269271094493790342764298,233863991549338920,176077074371998613532350672⟩
theorem c330:b330.Checked:=⟨valid75000_54946,Grid.Low.audit330.audit,drift74,tail75000,by decide+kernel⟩
def b331:Book:=⟨Grid.Low.plan331,x75000_54946,4105,2019925433,901,3000,1038,0,121,830,86308046637391207662903638500512,233863991549338920,175835231917802372749408960⟩
theorem c331:b331.Checked:=⟨valid75000_54946,Grid.Low.audit331.audit,drift75,tail75000,by decide+kernel⟩
def b332:Book:=⟨Grid.Low.plan332,x75000_54946,4105,2019925433,901,3000,1038,0,121,830,86435948041979622617690376914970,233863991549338920,172457493905109044172346288⟩
theorem c332:b332.Checked:=⟨valid75000_54946,Grid.Low.audit332.audit,drift76,tail75000,by decide+kernel⟩
def b333:Book:=⟨Grid.Low.plan333,x75000_54946,4105,2019925433,901,3000,1038,0,121,830,86505909966411915490119441435924,233863991549338920,170939032950242053700846720⟩
theorem c333:b333.Checked:=⟨valid75000_54946,Grid.Low.audit333.audit,drift77,tail75000,by decide+kernel⟩
def b334:Book:=⟨Grid.Low.plan334,x75000_54946,4105,2019925433,901,3000,1038,0,121,1050,86580733570193553990817427825082,233863991549338920,175169957626005698388515760⟩
theorem c334:b334.Checked:=⟨valid75000_54946,Grid.Low.audit334.audit,drift78,tail75000,by decide+kernel⟩
def b335:Book:=⟨Grid.Low.plan335,x75000_54946,4105,2019925433,901,3000,1038,0,121,1050,88106875394966505975417714018804,233863991549338920,175994647370990002333856000⟩
theorem c335:b335.Checked:=⟨valid75000_54946,Grid.Low.audit335.audit,drift79,tail75000,by decide+kernel⟩
theorem col1_2:Column 1038 1211 0 121 830 1050 901 3000:=
 ⟨(Row.extend 18 (Row.extend 8 (Row.extend 4 (Row.extend 2 (Row.extend 1 (Row.single c302) (Row.single c303)) (Row.extend 3 (Row.single c304) (Row.single c305))) (Row.extend 6 (Row.extend 5 (Row.single c306) (Row.single c307)) (Row.extend 7 (Row.single c308) (Row.single c309)))) (Row.extend 12 (Row.extend 10 (Row.extend 9 (Row.single c310) (Row.single c311)) (Row.extend 11 (Row.single c312) (Row.single c313))) (Row.extend 14 (Row.extend 13 (Row.single c314) (Row.single c315)) (Row.extend 16 (Row.single c316) (Row.single c317))))) (Row.extend 60 (Row.extend 32 (Row.extend 24 (Row.extend 20 (Row.single c318) (Row.single c319)) (Row.extend 28 (Row.single c320) (Row.single c321))) (Row.extend 48 (Row.extend 40 (Row.single c322) (Row.single c323)) (Row.extend 56 (Row.single c324) (Row.single c325)))) (Row.extend 74 (Row.extend 68 (Row.extend 64 (Row.single c326) (Row.single c327)) (Row.extend 72 (Row.single c328) (Row.single c329))) (Row.extend 78 (Row.extend 76 (Row.single c330) (Row.single c331)) (Row.extend 79 (Row.single c332) (Row.single c333)))))),
  (Row.extend 90 (Row.single c334) (Row.single c335))⟩
def b336:Book:=⟨Grid.Low.plan336,x52000_38096,2845,1977094433,3001,6000,1038,0,121,870,41566048281004412302041467705448,54041066286024870,21545946171700241807397036⟩
theorem c336:b336.Checked:=⟨valid52000_38096,Grid.Low.audit336.audit,drift80,tail52000,by decide+kernel⟩
def b337:Book:=⟨Grid.Low.plan337,x52000_38096,2845,1977094433,3001,6000,1038,0,121,870,39452867901138823064527943490384,54041066286024870,18843971495512139203129164⟩
theorem c337:b337.Checked:=⟨valid52000_38096,Grid.Low.audit337.audit,drift81,tail52000,by decide+kernel⟩
def b338:Book:=⟨Grid.Low.plan338,x52000_38096,2845,1977094433,3001,6000,1038,0,121,870,37339809729648518845036946400552,54041066286024870,17276794324457195452934730⟩
theorem c338:b338.Checked:=⟨valid52000_38096,Grid.Low.audit338.audit,drift82,tail52000,by decide+kernel⟩
def b339:Book:=⟨Grid.Low.plan339,x52000_38096,2845,1977094433,3001,6000,1038,0,121,870,36670643512150702561703933926800,54041066286024870,16895705060253511191187140⟩
theorem c339:b339.Checked:=⟨valid52000_38096,Grid.Low.audit339.audit,drift83,tail52000,by decide+kernel⟩
def b340:Book:=⟨Grid.Low.plan340,x52000_38096,2845,1977094433,3001,6000,1038,0,121,870,36001477294652886278370921453048,54041066286024870,15785401782735403259072712⟩
theorem c340:b340.Checked:=⟨valid52000_38096,Grid.Low.audit340.audit,drift84,tail52000,by decide+kernel⟩
def b341:Book:=⟨Grid.Low.plan341,x52000_38096,2845,1977094433,3001,6000,1038,0,121,870,35332433285530355013060436104528,54041066286024870,15562881131513275857157164⟩
theorem c341:b341.Checked:=⟨valid52000_38096,Grid.Low.audit341.audit,drift85,tail52000,by decide+kernel⟩
def b342:Book:=⟨Grid.Low.plan342,x52000_38096,2845,1977094433,3001,6000,1038,0,121,870,34663267068032538729727423630776,54041066286024870,14554893480235389280841856⟩
theorem c342:b342.Checked:=⟨valid52000_38096,Grid.Low.audit342.audit,drift86,tail52000,by decide+kernel⟩
def b343:Book:=⟨Grid.Low.plan343,x52000_38096,2845,1977094433,3001,6000,1038,0,121,870,34174602620830694065666975124688,54041066286024870,15203591008694800601205456⟩
theorem c343:b343.Checked:=⟨valid52000_38096,Grid.Low.audit343.audit,drift87,tail52000,by decide+kernel⟩
def b344:Book:=⟨Grid.Low.plan344,x52000_38096,2845,1977094433,3001,6000,1038,0,121,870,33685938173628849401606526618600,54041066286024870,16467691777439989243689456⟩
theorem c344:b344.Checked:=⟨valid52000_38096,Grid.Low.audit344.audit,drift88,tail52000,by decide+kernel⟩
def b345:Book:=⟨Grid.Low.plan345,x52000_38096,2845,1977094433,3001,6000,1038,0,121,870,33197273726427004737546078112512,54041066286024870,17488059822579193412655896⟩
theorem c345:b345.Checked:=⟨valid52000_38096,Grid.Low.audit345.audit,drift89,tail52000,by decide+kernel⟩
def b346:Book:=⟨Grid.Low.plan346,x52000_38096,2845,1977094433,3001,6000,1038,0,121,870,32708609279225160073485629606424,54041066286024870,18509195797947727058565585⟩
theorem c346:b346.Checked:=⟨valid52000_38096,Grid.Low.audit346.audit,drift90,tail52000,by decide+kernel⟩
def b347:Book:=⟨Grid.Low.plan347,x52000_38096,2845,1977094433,3001,6000,1038,0,121,870,30234547567142912615449504581264,54041066286024870,16794700337044698109823504⟩
theorem c347:b347.Checked:=⟨valid52000_38096,Grid.Low.audit347.audit,drift91,tail52000,by decide+kernel⟩
def b348:Book:=⟨Grid.Low.plan348,x52000_38096,2845,1977094433,3001,6000,1038,0,121,870,27760485855060665157413379556104,54041066286024870,14731958522752650011757792⟩
theorem c348:b348.Checked:=⟨valid52000_38096,Grid.Low.audit348.audit,drift92,tail52000,by decide+kernel⟩
def b349:Book:=⟨Grid.Low.plan349,x52000_38096,2845,1977094433,3001,6000,1038,0,121,870,22812362430896170241341129505784,54041066286024870,10881098392572960370316800⟩
theorem c349:b349.Checked:=⟨valid52000_38096,Grid.Low.audit349.audit,drift93,tail52000,by decide+kernel⟩
def b350:Book:=⟨Grid.Low.plan350,x52000_38096,2845,1977094433,3001,6000,1038,0,121,870,20752145123091936215607375812856,54041066286024870,10167718326324004397157584⟩
theorem c350:b350.Checked:=⟨valid52000_38096,Grid.Low.audit350.audit,drift94,tail52000,by decide+kernel⟩
def b351:Book:=⟨Grid.Low.plan351,x52000_38096,2845,1977094433,3001,6000,1038,0,121,870,18691805606912417171851094994696,54041066286024870,10251181555352417735989648⟩
theorem c351:b351.Checked:=⟨valid52000_38096,Grid.Low.audit351.audit,drift95,tail52000,by decide+kernel⟩
def b352:Book:=⟨Grid.Low.plan352,x52000_38096,2845,1977094433,3001,6000,1038,0,121,870,16632909371665820486338680751380,54041066286024870,10348301462160237065669664⟩
theorem c352:b352.Checked:=⟨valid52000_38096,Grid.Low.audit352.audit,drift96,tail52000,by decide+kernel⟩
def b353:Book:=⟨Grid.Low.plan353,x52000_38096,2845,1977094433,3001,6000,1038,0,121,870,15437419982968571683609063454604,54041066286024870,11897043629965310737588480⟩
theorem c353:b353.Checked:=⟨valid52000_38096,Grid.Low.audit353.audit,drift97,tail52000,by decide+kernel⟩
def b354:Book:=⟨Grid.Low.plan354,x52000_38096,2845,1977094433,3001,6000,1038,0,121,870,14330172050479877482972951755696,54041066286024870,16346329077767002779282100⟩
theorem c354:b354.Checked:=⟨valid52000_38096,Grid.Low.audit354.audit,drift98,tail52000,by decide+kernel⟩
def b355:Book:=⟨Grid.Low.plan355,x52000_38096,2845,1977094433,3001,6000,1038,0,121,870,13495095572733750752189682032106,54041066286024870,17549629517751912458796024⟩
theorem c355:b355.Checked:=⟨valid52000_38096,Grid.Low.audit355.audit,drift99,tail52000,by decide+kernel⟩
def b356:Book:=⟨Grid.Low.plan356,x52000_38096,2845,1977094433,3001,6000,1038,0,121,870,12195609584901056331178015968822,54041066286024870,20046399921215631877898016⟩
theorem c356:b356.Checked:=⟨valid52000_38096,Grid.Low.audit356.audit,drift100,tail52000,by decide+kernel⟩
def b357:Book:=⟨Grid.Low.plan357,x52000_38096,2845,1977094433,3001,6000,1038,0,121,870,13648215476535075578092249401480,54041066286024870,21745987519060993174095888⟩
theorem c357:b357.Checked:=⟨valid52000_38096,Grid.Low.audit357.audit,drift101,tail52000,by decide+kernel⟩
def b358:Book:=⟨Grid.Low.plan358,x52000_38096,2845,1977094433,3001,6000,1038,0,121,870,13076501193376228795380734970342,54041066286024870,24778286391798130650757330⟩
theorem c358:b358.Checked:=⟨valid52000_38096,Grid.Low.audit358.audit,drift102,tail52000,by decide+kernel⟩
def b359:Book:=⟨Grid.Low.plan359,x52000_38096,2845,1977094433,3001,6000,1038,0,121,870,13061987155614586435117008692760,54041066286024870,26589512079181906431855232⟩
theorem c359:b359.Checked:=⟨valid52000_38096,Grid.Low.audit359.audit,drift103,tail52000,by decide+kernel⟩
def b360:Book:=⟨Grid.Low.plan360,x52000_38096,2845,1977094433,3001,6000,1038,0,121,870,13300564763359785256146936581724,54041066286024870,26822083497985136953895520⟩
theorem c360:b360.Checked:=⟨valid52000_38096,Grid.Low.audit360.audit,drift104,tail52000,by decide+kernel⟩
def b361:Book:=⟨Grid.Low.plan361,x52000_38096,2845,1977094433,3001,6000,1038,0,121,870,13490067339690966264519787072896,54041066286024870,27593277723574030057877028⟩
theorem c361:b361.Checked:=⟨valid52000_38096,Grid.Low.audit361.audit,drift105,tail52000,by decide+kernel⟩
def b362:Book:=⟨Grid.Low.plan362,x52000_38096,2845,1977094433,3001,6000,1038,0,121,870,13521861823759345828301921929458,54041066286024870,27462141663472368896442840⟩
theorem c362:b362.Checked:=⟨valid52000_38096,Grid.Low.audit362.audit,drift106,tail52000,by decide+kernel⟩
def b363:Book:=⟨Grid.Low.plan363,x52000_38096,2845,1977094433,3001,6000,1038,0,121,870,13542019803047598978014765512236,54041066286024870,26881102786234650385361280⟩
theorem c363:b363.Checked:=⟨valid52000_38096,Grid.Low.audit363.audit,drift107,tail52000,by decide+kernel⟩
def b364:Book:=⟨Grid.Low.plan364,x52000_38096,2845,1977094433,3001,6000,1038,0,121,1050,13564817530827727711233761922456,54041066286024870,26845427842146178270692224⟩
theorem c364:b364.Checked:=⟨valid52000_38096,Grid.Low.audit364.audit,drift108,tail52000,by decide+kernel⟩
def b365:Book:=⟨Grid.Low.plan365,x52000_38096,2845,1977094433,3001,6000,1038,0,121,1050,13804429256287730454606296192640,54041066286024870,27531207866776293174296064⟩
theorem c365:b365.Checked:=⟨valid52000_38096,Grid.Low.audit365.audit,drift109,tail52000,by decide+kernel⟩
theorem col2_2:Column 1038 1211 0 121 870 1050 3001 6000:=
 ⟨(Row.extend 16 (Row.extend 7 (Row.extend 3 (Row.extend 1 (Row.single c336) (Row.extend 2 (Row.single c337) (Row.single c338))) (Row.extend 5 (Row.extend 4 (Row.single c339) (Row.single c340)) (Row.extend 6 (Row.single c341) (Row.single c342)))) (Row.extend 10 (Row.extend 8 (Row.single c343) (Row.extend 9 (Row.single c344) (Row.single c345))) (Row.extend 12 (Row.extend 11 (Row.single c346) (Row.single c347)) (Row.extend 14 (Row.single c348) (Row.single c349))))) (Row.extend 48 (Row.extend 24 (Row.extend 18 (Row.single c350) (Row.extend 20 (Row.single c351) (Row.single c352))) (Row.extend 32 (Row.extend 28 (Row.single c353) (Row.single c354)) (Row.extend 40 (Row.single c355) (Row.single c356)))) (Row.extend 68 (Row.extend 56 (Row.single c357) (Row.extend 64 (Row.single c358) (Row.single c359))) (Row.extend 76 (Row.extend 72 (Row.single c360) (Row.single c361)) (Row.extend 78 (Row.single c362) (Row.single c363)))))),
  (Row.extend 90 (Row.single c364) (Row.single c365))⟩
def b366:Book:=⟨Grid.Low.plan366,x37000_27107,2025,1930319433,6001,11000,1038,0,121,960,7389787124146433594344138677492,13854749722921008,3236465655849004712390688⟩
theorem c366:b366.Checked:=⟨valid37000_27107,Grid.Low.audit366.audit,drift110,tail37000,by decide+kernel⟩
def b367:Book:=⟨Grid.Low.plan367,x37000_27107,2025,1930319433,6001,11000,1038,0,121,960,6638577374914308468231266411532,13854749722921008,2665616241411676317239343⟩
theorem c367:b367.Checked:=⟨valid37000_27107,Grid.Low.audit367.audit,drift111,tail37000,by decide+kernel⟩
def b368:Book:=⟨Grid.Low.plan368,x37000_27107,2025,1930319433,6001,11000,1038,0,121,960,6400747905042869455495685812308,13854749722921008,2385381058326885750469872⟩
theorem c368:b368.Checked:=⟨valid37000_27107,Grid.Low.audit368.audit,drift112,tail37000,by decide+kernel⟩
def b369:Book:=⟨Grid.Low.plan369,x37000_27107,2025,1930319433,6001,11000,1038,0,121,960,6162948969893333772690122300556,13854749722921008,2201424844895231400549705⟩
theorem c369:b369.Checked:=⟨valid37000_27107,Grid.Low.audit369.audit,drift113,tail37000,by decide+kernel⟩
def b370:Book:=⟨Grid.Low.plan370,x37000_27107,2025,1930319433,6001,11000,1038,0,121,960,5989303485462694272850459567476,13854749722921008,2629372569168570518889450⟩
theorem c370:b370.Checked:=⟨valid37000_27107,Grid.Low.audit370.audit,drift114,tail37000,by decide+kernel⟩
def b371:Book:=⟨Grid.Low.plan371,x37000_27107,2025,1930319433,6001,11000,1038,0,121,960,5815658001032054773010796834396,13854749722921008,2995492594705022550008610⟩
theorem c371:b371.Checked:=⟨valid37000_27107,Grid.Low.audit371.audit,drift115,tail37000,by decide+kernel⟩
def b372:Book:=⟨Grid.Low.plan372,x37000_27107,2025,1930319433,6001,11000,1038,0,121,960,4936080280918330621106088836148,13854749722921008,2340722671732592968788520⟩
theorem c372:b372.Checked:=⟨valid37000_27107,Grid.Low.audit372.audit,drift116,tail37000,by decide+kernel⟩
def b373:Book:=⟨Grid.Low.plan373,x37000_27107,2025,1930319433,6001,11000,1038,0,121,960,3690335654773471760603981593860,13854749722921008,1593483987094785583941120⟩
theorem c373:b373.Checked:=⟨valid37000_27107,Grid.Low.audit373.audit,drift117,tail37000,by decide+kernel⟩
def b374:Book:=⟨Grid.Low.plan374,x37000_27107,2025,1930319433,6001,11000,1038,0,121,960,2958205148971927576367551669968,13854749722921008,1645893901431518656196136⟩
theorem c374:b374.Checked:=⟨valid37000_27107,Grid.Low.audit374.audit,drift118,tail37000,by decide+kernel⟩
def b375:Book:=⟨Grid.Low.plan375,x37000_27107,2025,1930319433,6001,11000,1038,0,121,960,2745862321665395778283706729616,13854749722921008,1948051624185350712118440⟩
theorem c375:b375.Checked:=⟨valid37000_27107,Grid.Low.audit375.audit,drift119,tail37000,by decide+kernel⟩
def b376:Book:=⟨Grid.Low.plan376,x37000_27107,2025,1930319433,6001,11000,1038,0,121,960,2400793767958990924476781166628,13854749722921008,3172433774814522739750400⟩
theorem c376:b376.Checked:=⟨valid37000_27107,Grid.Low.audit376.audit,drift120,tail37000,by decide+kernel⟩
def b377:Book:=⟨Grid.Low.plan377,x37000_27107,2025,1930319433,6001,11000,1038,0,121,960,2169900965458036339214218009470,13854749722921008,3484702951079310388410912⟩
theorem c377:b377.Checked:=⟨valid37000_27107,Grid.Low.audit377.audit,drift121,tail37000,by decide+kernel⟩
def b378:Book:=⟨Grid.Low.plan378,x37000_27107,2025,1930319433,6001,11000,1038,0,121,960,2428388620326723493292158202796,13854749722921008,3885209368729303442798176⟩
theorem c378:b378.Checked:=⟨valid37000_27107,Grid.Low.audit378.audit,drift122,tail37000,by decide+kernel⟩
def b379:Book:=⟨Grid.Low.plan379,x37000_27107,2025,1930319433,6001,11000,1038,0,121,960,2326826176518722259877950474864,13854749722921008,4306779802277281855453416⟩
theorem c379:b379.Checked:=⟨valid37000_27107,Grid.Low.audit379.audit,drift123,tail37000,by decide+kernel⟩
def b380:Book:=⟨Grid.Low.plan380,x37000_27107,2025,1930319433,6001,11000,1038,0,121,960,2324346086704611361961478759768,13854749722921008,4787662544991026251012836⟩
theorem c380:b380.Checked:=⟨valid37000_27107,Grid.Low.audit380.audit,drift124,tail37000,by decide+kernel⟩
def b381:Book:=⟨Grid.Low.plan381,x37000_27107,2025,1930319433,6001,11000,1038,0,121,960,2400557773253023379848157142408,13854749722921008,4895163590311948729573760⟩
theorem c381:b381.Checked:=⟨valid37000_27107,Grid.Low.audit381.audit,drift125,tail37000,by decide+kernel⟩
def b382:Book:=⟨Grid.Low.plan382,x37000_27107,2025,1930319433,6001,11000,1038,0,121,1050,2413915855509759785029820548548,13854749722921008,4788448121865439042349520⟩
theorem c382:b382.Checked:=⟨valid37000_27107,Grid.Low.audit382.audit,drift126,tail37000,by decide+kernel⟩
def b383:Book:=⟨Grid.Low.plan383,x37000_27107,2025,1930319433,6001,11000,1038,0,121,1050,2456631235615566632036168659968,13854749722921008,4787404445350551230253600⟩
theorem c383:b383.Checked:=⟨valid37000_27107,Grid.Low.audit383.audit,drift127,tail37000,by decide+kernel⟩
theorem col3_2:Column 1038 1211 0 121 960 1050 6001 11000:=
 ⟨(Row.extend 20 (Row.extend 8 (Row.extend 4 (Row.extend 2 (Row.single c366) (Row.single c367)) (Row.extend 6 (Row.single c368) (Row.single c369))) (Row.extend 12 (Row.extend 10 (Row.single c370) (Row.single c371)) (Row.extend 16 (Row.single c372) (Row.single c373)))) (Row.extend 48 (Row.extend 32 (Row.extend 24 (Row.single c374) (Row.single c375)) (Row.extend 40 (Row.single c376) (Row.single c377))) (Row.extend 64 (Row.extend 56 (Row.single c378) (Row.single c379)) (Row.extend 72 (Row.single c380) (Row.single c381))))),
  (Row.extend 90 (Row.single c382) (Row.single c383))⟩
theorem rootLane:Lane 1038 1211 0 121 false:=⟨col0_2,col1_2,col2_2,col3_2⟩
noncomputable section
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable{g:Decoders}{s:K}{U₀:Finset K}{h m:ℕ}
variable{r:I→K}{B₀ V:Polynomial K}{f:Decoders}{a:ℕ}

theorem root_price(hl:1038≤h)(hu:h≤1211)(hm:m<793)(shift:m+363≤h)
  (ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178305≤(marks r (g z)).card)
  (he:(a+968≤B₀.natDegree∧968≤B₀.natDegree+a) ∧
   h≤B₀.natDegree+a∧B₀.natDegree≤a+h)
  (lif:∀C τ:ℕ,2*h+m≤C→ C≤τ→47284+h≤τ+2*m→HasMixedLift g s U₀ h τ C):
  Price5 g s U₀ h m:=by
 intro P F H Γ d hs hx hy ha ha' hb hb' on₀ law graph light
 rw[show mainBand h m=false by unfold mainBand;exact decide_eq_false (by omega)]
 have top:h≤5526:=by omega
 exact rootLane.price hl hl hu (Nat.zero_le m) (by omega) (by omega)
  hx hy ha ha' hb hb' on₀ (samples72 ch agree he (by omega) top hs)
  (weight_nn72 h) (weight_ceiling top) hs ch agree he lif law graph light (weight_rate h).le
end

end Iris71.Geo.Radial.Quintic.Catalog.Low
namespace Iris71.Geo.Radial.Quintic.Catalog
set_option backward.isDefEq.respectTransparency false
open Atlas71.Physical.Mixed.Numeric
set_option maxHeartbeats 8000000
set_option maxRecDepth 44000
def b256:Book:=⟨Grid.plan256,x88021_64486,4817,2091702233,1,900,1092,0,62,785,613454255594694595940557515229416,443663901883923216,378731907314808693946137936⟩
theorem c256:b256.Checked:=⟨valid88021_64486,Grid.audit256.audit,drift0,tail88021,by decide+kernel⟩
def b257:Book:=⟨Grid.plan257,x88021_64486,4817,2091702233,1,900,1092,0,62,785,582257112163039076031075315938832,443663901883923216,338070892111024211662738176⟩
theorem c257:b257.Checked:=⟨valid88021_64486,Grid.audit257.audit,drift1,tail88021,by decide+kernel⟩
def b258:Book:=⟨Grid.plan258,x88021_64486,4817,2091702233,1,900,1092,0,62,785,551059968731383556121593116648248,443663901883923216,309692812363266813829380060⟩
theorem c258:b258.Checked:=⟨valid88021_64486,Grid.audit258.audit,drift2,tail88021,by decide+kernel⟩
def b259:Book:=⟨Grid.plan259,x88021_64486,4817,2091702233,1,900,1092,0,62,785,541173615350185891281533717837664,443663901883923216,305511054358963170926034960⟩
theorem c259:b259.Checked:=⟨valid88021_64486,Grid.audit259.audit,drift3,tail88021,by decide+kernel⟩
def b260:Book:=⟨Grid.plan260,x88021_64486,4817,2091702233,1,900,1092,0,62,785,531287261968988226441474319027080,443663901883923216,290632935149352911269928610⟩
theorem c260:b260.Checked:=⟨valid88021_64486,Grid.audit260.audit,drift4,tail88021,by decide+kernel⟩
def b261:Book:=⟨Grid.plan261,x88021_64486,4817,2091702233,1,900,1092,0,62,785,521400908587790561601414920216496,443663901883923216,277116987832015197624848480⟩
theorem c261:b261.Checked:=⟨valid88021_64486,Grid.audit261.audit,drift5,tail88021,by decide+kernel⟩
def b262:Book:=⟨Grid.plan262,x88021_64486,4817,2091702233,1,900,1092,0,62,785,511514555206592896761355521405912,443663901883923216,307855702431335075414820840⟩
theorem c262:b262.Checked:=⟨valid88021_64486,Grid.audit262.audit,drift6,tail88021,by decide+kernel⟩
def b263:Book:=⟨Grid.plan263,x88021_64486,4817,2091702233,1,900,1092,0,62,785,504292050581702463804973972655328,443663901883923216,320136710130087837363099936⟩
theorem c263:b263.Checked:=⟨valid88021_64486,Grid.audit263.audit,drift7,tail88021,by decide+kernel⟩
def b264:Book:=⟨Grid.plan264,x88021_64486,4817,2091702233,1,900,1092,0,62,785,497069545956812030848592423904744,443663901883923216,332675957209468416541390440⟩
theorem c264:b264.Checked:=⟨valid88021_64486,Grid.audit264.audit,drift8,tail88021,by decide+kernel⟩
def b265:Book:=⟨Grid.plan265,x88021_64486,4817,2091702233,1,900,1092,0,62,785,489847041331921597892210875154160,443663901883923216,345571950521241539028232056⟩
theorem c265:b265.Checked:=⟨valid88021_64486,Grid.audit265.audit,drift9,tail88021,by decide+kernel⟩
def b266:Book:=⟨Grid.plan266,x88021_64486,4817,2091702233,1,900,1092,0,62,785,482624536707031164935829326403576,443663901883923216,356372355433637309183347070⟩
theorem c266:b266.Checked:=⟨valid88021_64486,Grid.audit266.audit,drift10,tail88021,by decide+kernel⟩
def b267:Book:=⟨Grid.plan267,x88021_64486,4817,2091702233,1,900,1092,0,62,785,446099695762761181258991426992992,443663901883923216,320473990519499395616842728⟩
theorem c267:b267.Checked:=⟨valid88021_64486,Grid.audit267.audit,drift11,tail88021,by decide+kernel⟩
def b268:Book:=⟨Grid.plan268,x88021_64486,4817,2091702233,1,900,1092,0,62,785,409574854818491197582153527582408,443663901883923216,283786821026290360970828640⟩
theorem c268:b268.Checked:=⟨valid88021_64486,Grid.audit268.audit,drift12,tail88021,by decide+kernel⟩
def b269:Book:=⟨Grid.plan269,x88021_64486,4817,2091702233,1,900,1092,0,62,785,373050013874221213905315628171824,443663901883923216,245550746437165307736885960⟩
theorem c269:b269.Checked:=⟨valid88021_64486,Grid.audit269.audit,drift13,tail88021,by decide+kernel⟩
def b270:Book:=⟨Grid.plan270,x88021_64486,4817,2091702233,1,900,1092,0,62,785,336525172929951230228477728761240,443663901883923216,217846941101019590841728280⟩
theorem c270:b270.Checked:=⟨valid88021_64486,Grid.audit270.audit,drift14,tail88021,by decide+kernel⟩
def b271:Book:=⟨Grid.plan271,x88021_64486,4817,2091702233,1,900,1092,0,62,785,321311122036139101621062629830656,443663901883923216,211714091855125990815610368⟩
theorem c271:b271.Checked:=⟨valid88021_64486,Grid.audit271.audit,drift15,tail88021,by decide+kernel⟩
def b272:Book:=⟨Grid.plan272,x88021_64486,4817,2091702233,1,900,1092,0,62,785,306097071142326973013647530900072,443663901883923216,207945645841446096024346752⟩
theorem c272:b272.Checked:=⟨valid88021_64486,Grid.audit272.audit,drift16,tail88021,by decide+kernel⟩
def b273:Book:=⟨Grid.plan273,x88021_64486,4817,2091702233,1,900,1092,0,62,785,290883020248514844406232431969488,443663901883923216,204557576015499787238429184⟩
theorem c273:b273.Checked:=⟨valid88021_64486,Grid.audit273.audit,drift17,tail88021,by decide+kernel⟩
def b274:Book:=⟨Grid.plan274,x88021_64486,4817,2091702233,1,900,1092,0,62,785,275668969354702715798817333038904,443663901883923216,200550919772332309203851520⟩
theorem c274:b274.Checked:=⟨valid88021_64486,Grid.audit274.audit,drift18,tail88021,by decide+kernel⟩
def b275:Book:=⟨Grid.plan275,x88021_64486,4817,2091702233,1,900,1092,0,62,785,245260563246982428538888492067676,443663901883923216,198157075872897766766608704⟩
theorem c275:b275.Checked:=⟨valid88021_64486,Grid.audit275.audit,drift19,tail88021,by decide+kernel⟩
def b276:Book:=⟨Grid.plan276,x88021_64486,4817,2091702233,1,900,1092,0,62,785,236292071077972877020261190045508,443663901883923216,210532884449521055961503744⟩
theorem c276:b276.Checked:=⟨valid88021_64486,Grid.audit276.audit,drift20,tail88021,by decide+kernel⟩
def b277:Book:=⟨Grid.plan277,x88021_64486,4817,2091702233,1,900,1092,0,62,785,227579377225818485423576167392000,443663901883923216,219738921872615673555302400⟩
theorem c277:b277.Checked:=⟨valid88021_64486,Grid.audit277.audit,drift21,tail88021,by decide+kernel⟩
def b278:Book:=⟨Grid.plan278,x88021_64486,4817,2091702233,1,900,1092,0,62,785,211210325742339516753291749928732,443663901883923216,243074125704070323114244608⟩
theorem c278:b278.Checked:=⟨valid88021_64486,Grid.audit278.audit,drift22,tail88021,by decide+kernel⟩
def b279:Book:=⟨Grid.plan279,x88021_64486,4817,2091702233,1,900,1092,0,62,785,198866109484215930841585287992856,443663901883923216,263956651280730149266766400⟩
theorem c279:b279.Checked:=⟨valid88021_64486,Grid.audit279.audit,drift23,tail88021,by decide+kernel⟩
def b280:Book:=⟨Grid.plan280,x88021_64486,4817,2091702233,1,900,1092,0,62,785,188675604396528169552798386749172,443663901883923216,283466121057720467428056896⟩
theorem c280:b280.Checked:=⟨valid88021_64486,Grid.audit280.audit,drift24,tail88021,by decide+kernel⟩
def b281:Book:=⟨Grid.plan281,x88021_64486,4817,2091702233,1,900,1092,0,62,785,179666460460512015943536054029952,443663901883923216,299664815402271372926171208⟩
theorem c281:b281.Checked:=⟨valid88021_64486,Grid.audit281.audit,drift25,tail88021,by decide+kernel⟩
def b282:Book:=⟨Grid.plan282,x88021_64486,4817,2091702233,1,900,1092,0,62,785,187635310810500196895103798397560,443663901883923216,312366064168004213017916928⟩
theorem c282:b282.Checked:=⟨valid88021_64486,Grid.audit282.audit,drift26,tail88021,by decide+kernel⟩
def b283:Book:=⟨Grid.plan283,x88021_64486,4817,2091702233,1,900,1092,0,62,785,201054957427739479960791220565412,443663901883923216,324143945397942301465614000⟩
theorem c283:b283.Checked:=⟨valid88021_64486,Grid.audit283.audit,drift27,tail88021,by decide+kernel⟩
def b284:Book:=⟨Grid.plan284,x88021_64486,4817,2091702233,1,900,1092,0,62,785,199085320901662295971008269645676,443663901883923216,340456704506161059400157952⟩
theorem c284:b284.Checked:=⟨valid88021_64486,Grid.audit284.audit,drift28,tail88021,by decide+kernel⟩
def b285:Book:=⟨Grid.plan285,x88021_64486,4817,2091702233,1,900,1092,0,62,785,192603186579847629940082463381072,443663901883923216,363194190825066085558957056⟩
theorem c285:b285.Checked:=⟨valid88021_64486,Grid.audit285.audit,drift29,tail88021,by decide+kernel⟩
def b286:Book:=⟨Grid.plan286,x88021_64486,4817,2091702233,1,900,1092,0,62,785,188984478298641131411644653018660,443663901883923216,383212951942894817500563456⟩
theorem c286:b286.Checked:=⟨valid88021_64486,Grid.audit286.audit,drift30,tail88021,by decide+kernel⟩
def b287:Book:=⟨Grid.plan287,x88021_64486,4817,2091702233,1,900,1092,0,62,785,192370959706772876545436677013040,443663901883923216,393844205855162658975731712⟩
theorem c287:b287.Checked:=⟨valid88021_64486,Grid.audit287.audit,drift31,tail88021,by decide+kernel⟩
def b288:Book:=⟨Grid.plan288,x88021_64486,4817,2091702233,1,900,1092,0,62,785,194110630145056664632102360565064,443663901883923216,394864006450639615027180416⟩
theorem c288:b288.Checked:=⟨valid88021_64486,Grid.audit288.audit,drift32,tail88021,by decide+kernel⟩
def b289:Book:=⟨Grid.plan289,x88021_64486,4817,2091702233,1,900,1092,0,62,785,195878226084760853214579878005644,443663901883923216,398366818987155210544123008⟩
theorem c289:b289.Checked:=⟨valid88021_64486,Grid.audit289.audit,drift33,tail88021,by decide+kernel⟩
def b290:Book:=⟨Grid.plan290,x88021_64486,4817,2091702233,1,900,1092,0,62,785,197671743202923577745088224308224,443663901883923216,401313926162307549869960040⟩
theorem c290:b290.Checked:=⟨valid88021_64486,Grid.audit290.audit,drift34,tail88021,by decide+kernel⟩
def b291:Book:=⟨Grid.plan291,x88021_64486,4817,2091702233,1,900,1092,0,62,785,198577646227662332575351001846400,443663901883923216,403147313019900756308897280⟩
theorem c291:b291.Checked:=⟨valid88021_64486,Grid.audit291.audit,drift35,tail88021,by decide+kernel⟩
def b292:Book:=⟨Grid.plan292,x88021_64486,4817,2091702233,1,900,1092,0,62,785,198663909076314649012291734523752,443663901883923216,407655154184677052084557488⟩
theorem c292:b292.Checked:=⟨valid88021_64486,Grid.audit292.audit,drift36,tail88021,by decide+kernel⟩
def b293:Book:=⟨Grid.plan293,x88021_64486,4817,2091702233,1,900,1092,0,62,785,198762740743977786809559594847560,443663901883923216,402600270395330458742850000⟩
theorem c293:b293.Checked:=⟨valid88021_64486,Grid.audit293.audit,drift37,tail88021,by decide+kernel⟩
def b294:Book:=⟨Grid.plan294,x88021_64486,4817,2091702233,1,900,1092,0,62,785,198872209699447848961658905861812,443663901883923216,399872110766702280609000000⟩
theorem c294:b294.Checked:=⟨valid88021_64486,Grid.audit294.audit,drift38,tail88021,by decide+kernel⟩
def b295:Book:=⟨Grid.plan295,x88021_64486,4817,2091702233,1,900,1092,0,62,785,198992734391309937876838092587844,443663901883923216,398040907585147692369062624⟩
theorem c295:b295.Checked:=⟨valid88021_64486,Grid.audit295.audit,drift39,tail88021,by decide+kernel⟩
def b296:Book:=⟨Grid.plan296,x88021_64486,4817,2091702233,1,900,1092,0,62,785,199124735224572517723788505388016,443663901883923216,400891471010202737263125000⟩
theorem c296:b296.Checked:=⟨valid88021_64486,Grid.audit296.audit,drift40,tail88021,by decide+kernel⟩
def b297:Book:=⟨Grid.plan297,x88021_64486,4817,2091702233,1,900,1092,0,62,785,199266344235763938495704337848088,443663901883923216,399577092620700375819555840⟩
theorem c297:b297.Checked:=⟨valid88021_64486,Grid.audit297.audit,drift41,tail88021,by decide+kernel⟩
def b298:Book:=⟨Grid.plan298,x88021_64486,4817,2091702233,1,900,1092,0,62,785,199418011626488048360287602916536,443663901883923216,396584866209607724957280000⟩
theorem c298:b298.Checked:=⟨valid88021_64486,Grid.audit298.audit,drift42,tail88021,by decide+kernel⟩
def b299:Book:=⟨Grid.plan299,x88021_64486,4817,2091702233,1,900,1092,0,62,785,199579430689749892497899527910448,443663901883923216,393919173600396675580368000⟩
theorem c299:b299.Checked:=⟨valid88021_64486,Grid.audit299.audit,drift43,tail88021,by decide+kernel⟩
def b300:Book:=⟨Grid.plan300,x88021_64486,4817,2091702233,1,900,1092,0,62,1050,199751060423745073443792438490680,443663901883923216,393707294411434751365707600⟩
theorem c300:b300.Checked:=⟨valid88021_64486,Grid.audit300.audit,drift44,tail88021,by decide+kernel⟩
def b301:Book:=⟨Grid.plan301,x88021_64486,4817,2091702233,1,900,1092,0,62,1050,203266581256614409825431929722620,443663901883923216,397097675329585065873214464⟩
theorem c301:b301.Checked:=⟨valid88021_64486,Grid.audit301.audit,drift45,tail88021,by decide+kernel⟩
theorem col0_2:Column 1092 1211 0 62 785 1050 1 900:=
 ⟨(Row.extend 28 (Row.extend 11 (Row.extend 5 (Row.extend 2 (Row.extend 1 (Row.single c256) (Row.single c257)) (Row.extend 3 (Row.single c258) (Row.extend 4 (Row.single c259) (Row.single c260)))) (Row.extend 8 (Row.extend 6 (Row.single c261) (Row.extend 7 (Row.single c262) (Row.single c263))) (Row.extend 9 (Row.single c264) (Row.extend 10 (Row.single c265) (Row.single c266))))) (Row.extend 16 (Row.extend 13 (Row.extend 12 (Row.single c267) (Row.single c268)) (Row.extend 14 (Row.single c269) (Row.extend 15 (Row.single c270) (Row.single c271)))) (Row.extend 20 (Row.extend 17 (Row.single c272) (Row.extend 18 (Row.single c273) (Row.single c274))) (Row.extend 22 (Row.single c275) (Row.extend 24 (Row.single c276) (Row.single c277)))))) (Row.extend 68 (Row.extend 48 (Row.extend 36 (Row.extend 32 (Row.single c278) (Row.single c279)) (Row.extend 40 (Row.single c280) (Row.extend 44 (Row.single c281) (Row.single c282)))) (Row.extend 60 (Row.extend 52 (Row.single c283) (Row.extend 56 (Row.single c284) (Row.single c285))) (Row.extend 64 (Row.single c286) (Row.extend 66 (Row.single c287) (Row.single c288))))) (Row.extend 74 (Row.extend 71 (Row.extend 70 (Row.single c289) (Row.single c290)) (Row.extend 72 (Row.single c291) (Row.extend 73 (Row.single c292) (Row.single c293)))) (Row.extend 77 (Row.extend 75 (Row.single c294) (Row.extend 76 (Row.single c295) (Row.single c296))) (Row.extend 78 (Row.single c297) (Row.extend 79 (Row.single c298) (Row.single c299))))))),
  (Row.extend 90 (Row.single c300) (Row.single c301))⟩
def b302:Book:=⟨Grid.plan302,x75000_54946,4105,2019925433,901,3000,1092,0,62,830,265642368307605701249768818785984,233863991549338920,164090266358415781180134200⟩
theorem c302:b302.Checked:=⟨valid75000_54946,Grid.audit302.audit,drift46,tail75000,by decide+kernel⟩
def b303:Book:=⟨Grid.plan303,x75000_54946,4105,2019925433,901,3000,1092,0,62,830,252135600577974685264338202521318,233863991549338920,144841848703687876835493888⟩
theorem c303:b303.Checked:=⟨valid75000_54946,Grid.audit303.audit,drift47,tail75000,by decide+kernel⟩
def b304:Book:=⟨Grid.plan304,x75000_54946,4105,2019925433,901,3000,1092,0,62,830,238628291337976012888876848781002,233863991549338920,130488172729723925647011120⟩
theorem c304:b304.Checked:=⟨valid75000_54946,Grid.audit304.audit,drift48,tail75000,by decide+kernel⟩
def b305:Book:=⟨Grid.plan305,x75000_54946,4105,2019925433,901,3000,1092,0,62,830,234348860273209883027212817592336,233863991549338920,131238563452655895786903640⟩
theorem c305:b305.Checked:=⟨valid75000_54946,Grid.audit305.audit,drift49,tail75000,by decide+kernel⟩
def b306:Book:=⟨Grid.plan306,x75000_54946,4105,2019925433,901,3000,1092,0,62,830,230069970718811409555579523879320,233863991549338920,123058728068715108451078528⟩
theorem c306:b306.Checked:=⟨valid75000_54946,Grid.audit306.audit,drift50,tail75000,by decide+kernel⟩
def b307:Book:=⟨Grid.plan307,x75000_54946,4105,2019925433,901,3000,1092,0,62,830,225791081164412936083946230166304,233863991549338920,120640139139729079828343844⟩
theorem c307:b307.Checked:=⟨valid75000_54946,Grid.audit307.audit,drift51,tail75000,by decide+kernel⟩
def b308:Book:=⟨Grid.plan308,x75000_54946,4105,2019925433,901,3000,1092,0,62,830,221511650099646806222282198977638,233863991549338920,134316430463192674437724185⟩
theorem c308:b308.Checked:=⟨valid75000_54946,Grid.audit308.audit,drift52,tail75000,by decide+kernel⟩
def b309:Book:=⟨Grid.plan309,x75000_54946,4105,2019925433,901,3000,1092,0,62,830,218386177628356443516119728399122,233863991549338920,139748282839901371459507542⟩
theorem c309:b309.Checked:=⟨valid75000_54946,Grid.audit309.audit,drift53,tail75000,by decide+kernel⟩
def b310:Book:=⟨Grid.plan310,x75000_54946,4105,2019925433,901,3000,1092,0,62,830,215260705157066080809957257820606,233863991549338920,145023527821691227566946470⟩
theorem c310:b310.Checked:=⟨valid75000_54946,Grid.audit310.audit,drift54,tail75000,by decide+kernel⟩
def b311:Book:=⟨Grid.plan311,x75000_54946,4105,2019925433,901,3000,1092,0,62,830,212135232685775718103794787242090,233863991549338920,150569283676463105770396150⟩
theorem c311:b311.Checked:=⟨valid75000_54946,Grid.audit311.audit,drift55,tail75000,by decide+kernel⟩
def b312:Book:=⟨Grid.plan312,x75000_54946,4105,2019925433,901,3000,1092,0,62,830,209009760214485355397632316663574,233863991549338920,155338238290327015825190484⟩
theorem c312:b312.Checked:=⟨valid75000_54946,Grid.audit312.audit,drift56,tail75000,by decide+kernel⟩
def b313:Book:=⟨Grid.plan313,x75000_54946,4105,2019925433,901,3000,1092,0,62,830,193195616808270461491229316654258,233863991549338920,137333191553123077559918970⟩
theorem c313:b313.Checked:=⟨valid75000_54946,Grid.audit313.audit,drift57,tail75000,by decide+kernel⟩
def b314:Book:=⟨Grid.plan314,x75000_54946,4105,2019925433,901,3000,1092,0,62,830,177381473402055567584826316644942,233863991549338920,124306825492424517207916500⟩
theorem c314:b314.Checked:=⟨valid75000_54946,Grid.audit314.audit,drift58,tail75000,by decide+kernel⟩
def b315:Book:=⟨Grid.plan315,x75000_54946,4105,2019925433,901,3000,1092,0,62,830,161566788485473017288392579159976,233863991549338920,105845726423981148753186496⟩
theorem c315:b315.Checked:=⟨valid75000_54946,Grid.audit315.audit,drift59,tail75000,by decide+kernel⟩
def b316:Book:=⟨Grid.plan316,x75000_54946,4105,2019925433,901,3000,1092,0,62,830,145752645079258123381989579150660,233863991549338920,94983510245370517447378200⟩
theorem c316:b316.Checked:=⟨valid75000_54946,Grid.audit316.audit,drift60,tail75000,by decide+kernel⟩
def b317:Book:=⟨Grid.plan317,x75000_54946,4105,2019925433,901,3000,1092,0,62,830,132580656127661076986808961710978,233863991549338920,89018037068889540134086770⟩
theorem c317:b317.Checked:=⟨valid75000_54946,Grid.audit317.audit,drift61,tail75000,by decide+kernel⟩
def b318:Book:=⟨Grid.plan318,x75000_54946,4105,2019925433,901,3000,1092,0,62,830,119408667176064030591628344271296,233863991549338920,87463135405042021418887890⟩
theorem c318:b318.Checked:=⟨valid75000_54946,Grid.audit318.audit,drift62,tail75000,by decide+kernel⟩
def b319:Book:=⟨Grid.plan319,x75000_54946,4105,2019925433,901,3000,1092,0,62,830,106244628561792699364224830524596,233863991549338920,86647446981009452925097040⟩
theorem c319:b319.Checked:=⟨valid75000_54946,Grid.audit319.audit,drift63,tail75000,by decide+kernel⟩
def b320:Book:=⟨Grid.plan320,x75000_54946,4105,2019925433,901,3000,1092,0,62,830,98595140444998643058061373635956,233863991549338920,96471508062912646761243104⟩
theorem c320:b320.Checked:=⟨valid75000_54946,Grid.audit320.audit,drift64,tail75000,by decide+kernel⟩
def b321:Book:=⟨Grid.plan321,x75000_54946,4105,2019925433,901,3000,1092,0,62,830,91512037526551268237188379465892,233863991549338920,107012829459317162296526208⟩
theorem c321:b321.Checked:=⟨valid75000_54946,Grid.audit321.audit,drift65,tail75000,by decide+kernel⟩
def b322:Book:=⟨Grid.plan322,x75000_54946,4105,2019925433,901,3000,1092,0,62,830,86170221647538851816630591793828,233863991549338920,112607238508225843285555712⟩
theorem c322:b322.Checked:=⟨valid75000_54946,Grid.audit322.audit,drift66,tail75000,by decide+kernel⟩
def b323:Book:=⟨Grid.plan323,x75000_54946,4105,2019925433,901,3000,1092,0,62,830,77860549081838250703148041242432,233863991549338920,128465381596558614793328640⟩
theorem c323:b323.Checked:=⟨valid75000_54946,Grid.audit323.audit,drift67,tail75000,by decide+kernel⟩
def b324:Book:=⟨Grid.plan324,x75000_54946,4105,2019925433,901,3000,1092,0,62,830,87131758711792584836079593091504,233863991549338920,140050743100605309908075712⟩
theorem c324:b324.Checked:=⟨valid75000_54946,Grid.audit324.audit,drift68,tail75000,by decide+kernel⟩
def b325:Book:=⟨Grid.plan325,x75000_54946,4105,2019925433,901,3000,1092,0,62,830,83474365479157694960442072415566,233863991549338920,156499689861269802937143424⟩
theorem c325:b325.Checked:=⟨valid75000_54946,Grid.audit325.audit,drift69,tail75000,by decide+kernel⟩
def b326:Book:=⟨Grid.plan326,x75000_54946,4105,2019925433,901,3000,1092,0,62,830,81908538805836013171607007183696,233863991549338920,165458449921131013686719040⟩
theorem c326:b326.Checked:=⟨valid75000_54946,Grid.audit326.audit,drift70,tail75000,by decide+kernel⟩
def b327:Book:=⟨Grid.plan327,x75000_54946,4105,2019925433,901,3000,1092,0,62,830,83377466632168443228755278914984,233863991549338920,172549182912444576675937440⟩
theorem c327:b327.Checked:=⟨valid75000_54946,Grid.audit327.audit,drift71,tail75000,by decide+kernel⟩
def b328:Book:=⟨Grid.plan328,x75000_54946,4105,2019925433,901,3000,1092,0,62,830,84898657398070543421801539096488,233863991549338920,171003091687304755949246784⟩
theorem c328:b328.Checked:=⟨valid75000_54946,Grid.audit328.audit,drift72,tail75000,by decide+kernel⟩
def b329:Book:=⟨Grid.plan329,x75000_54946,4105,2019925433,901,3000,1092,0,62,830,86106922293526234266683443438728,233863991549338920,175759911039952760008569984⟩
theorem c329:b329.Checked:=⟨valid75000_54946,Grid.audit329.audit,drift73,tail75000,by decide+kernel⟩
def b330:Book:=⟨Grid.plan330,x75000_54946,4105,2019925433,901,3000,1092,0,62,830,86198112269271094493790342764298,233863991549338920,173752444307030814503342544⟩
theorem c330:b330.Checked:=⟨valid75000_54946,Grid.audit330.audit,drift74,tail75000,by decide+kernel⟩
def b331:Book:=⟨Grid.plan331,x75000_54946,4105,2019925433,901,3000,1092,0,62,830,86308046637391207662903638500512,233863991549338920,173444121405966120260541760⟩
theorem c331:b331.Checked:=⟨valid75000_54946,Grid.audit331.audit,drift75,tail75000,by decide+kernel⟩
def b332:Book:=⟨Grid.plan332,x75000_54946,4105,2019925433,901,3000,1092,0,62,830,86435948041979622617690376914970,233863991549338920,170062942857413644202748944⟩
theorem c332:b332.Checked:=⟨valid75000_54946,Grid.audit332.audit,drift76,tail75000,by decide+kernel⟩
def b333:Book:=⟨Grid.plan333,x75000_54946,4105,2019925433,901,3000,1092,0,62,830,86505909966411915490119441435924,233863991549338920,168560904661433443869050880⟩
theorem c333:b333.Checked:=⟨valid75000_54946,Grid.audit333.audit,drift77,tail75000,by decide+kernel⟩
def b334:Book:=⟨Grid.plan334,x75000_54946,4105,2019925433,901,3000,1092,0,62,1050,86580733570193553990817427825082,233863991549338920,172707554756317838445831024⟩
theorem c334:b334.Checked:=⟨valid75000_54946,Grid.audit334.audit,drift78,tail75000,by decide+kernel⟩
def b335:Book:=⟨Grid.plan335,x75000_54946,4105,2019925433,901,3000,1092,0,62,1050,88106875394966505975417714018804,233863991549338920,173426122473285584607566400⟩
theorem c335:b335.Checked:=⟨valid75000_54946,Grid.audit335.audit,drift79,tail75000,by decide+kernel⟩
theorem col1_2:Column 1092 1211 0 62 830 1050 901 3000:=
 ⟨(Row.extend 18 (Row.extend 8 (Row.extend 4 (Row.extend 2 (Row.extend 1 (Row.single c302) (Row.single c303)) (Row.extend 3 (Row.single c304) (Row.single c305))) (Row.extend 6 (Row.extend 5 (Row.single c306) (Row.single c307)) (Row.extend 7 (Row.single c308) (Row.single c309)))) (Row.extend 12 (Row.extend 10 (Row.extend 9 (Row.single c310) (Row.single c311)) (Row.extend 11 (Row.single c312) (Row.single c313))) (Row.extend 14 (Row.extend 13 (Row.single c314) (Row.single c315)) (Row.extend 16 (Row.single c316) (Row.single c317))))) (Row.extend 60 (Row.extend 32 (Row.extend 24 (Row.extend 20 (Row.single c318) (Row.single c319)) (Row.extend 28 (Row.single c320) (Row.single c321))) (Row.extend 48 (Row.extend 40 (Row.single c322) (Row.single c323)) (Row.extend 56 (Row.single c324) (Row.single c325)))) (Row.extend 74 (Row.extend 68 (Row.extend 64 (Row.single c326) (Row.single c327)) (Row.extend 72 (Row.single c328) (Row.single c329))) (Row.extend 78 (Row.extend 76 (Row.single c330) (Row.single c331)) (Row.extend 79 (Row.single c332) (Row.single c333)))))),
  (Row.extend 90 (Row.single c334) (Row.single c335))⟩
def b336:Book:=⟨Grid.plan336,x52000_38096,2845,1977094433,3001,6000,1092,0,62,870,41566048281004412302041467705448,54041066286024870,23948943901022096576485376⟩
theorem c336:b336.Checked:=⟨valid52000_38096,Grid.audit336.audit,drift80,tail52000,by decide+kernel⟩
def b337:Book:=⟨Grid.plan337,x52000_38096,2845,1977094433,3001,6000,1092,0,62,870,39452867901138823064527943490384,54041066286024870,21104684058584998805057568⟩
theorem c337:b337.Checked:=⟨valid52000_38096,Grid.audit337.audit,drift81,tail52000,by decide+kernel⟩
def b338:Book:=⟨Grid.plan338,x52000_38096,2845,1977094433,3001,6000,1092,0,62,870,37339809729648518845036946400552,54041066286024870,19208914145548779140383800⟩
theorem c338:b338.Checked:=⟨valid52000_38096,Grid.audit338.audit,drift82,tail52000,by decide+kernel⟩
def b339:Book:=⟨Grid.plan339,x52000_38096,2845,1977094433,3001,6000,1092,0,62,870,36670643512150702561703933926800,54041066286024870,19068678322357595226336600⟩
theorem c339:b339.Checked:=⟨valid52000_38096,Grid.audit339.audit,drift83,tail52000,by decide+kernel⟩
def b340:Book:=⟨Grid.plan340,x52000_38096,2845,1977094433,3001,6000,1092,0,62,870,36001477294652886278370921453048,54041066286024870,17929691127760518949363904⟩
theorem c340:b340.Checked:=⟨valid52000_38096,Grid.audit340.audit,drift84,tail52000,by decide+kernel⟩
def b341:Book:=⟨Grid.plan341,x52000_38096,2845,1977094433,3001,6000,1092,0,62,870,35332433285530355013060436104528,54041066286024870,17760708348542788504789760⟩
theorem c341:b341.Checked:=⟨valid52000_38096,Grid.audit341.audit,drift85,tail52000,by decide+kernel⟩
def b342:Book:=⟨Grid.plan342,x52000_38096,2845,1977094433,3001,6000,1092,0,62,870,34663267068032538729727423630776,54041066286024870,20476350187533132296502736⟩
theorem c342:b342.Checked:=⟨valid52000_38096,Grid.audit342.audit,drift86,tail52000,by decide+kernel⟩
def b343:Book:=⟨Grid.plan343,x52000_38096,2845,1977094433,3001,6000,1092,0,62,870,34174602620830694065666975124688,54041066286024870,21304714733977842723807448⟩
theorem c343:b343.Checked:=⟨valid52000_38096,Grid.audit343.audit,drift87,tail52000,by decide+kernel⟩
def b344:Book:=⟨Grid.plan344,x52000_38096,2845,1977094433,3001,6000,1092,0,62,870,33685938173628849401606526618600,54041066286024870,22152258444685793853819088⟩
theorem c344:b344.Checked:=⟨valid52000_38096,Grid.audit344.audit,drift88,tail52000,by decide+kernel⟩
def b345:Book:=⟨Grid.plan345,x52000_38096,2845,1977094433,3001,6000,1092,0,62,870,33197273726427004737546078112512,54041066286024870,23017292034196337061014072⟩
theorem c345:b345.Checked:=⟨valid52000_38096,Grid.audit345.audit,drift89,tail52000,by decide+kernel⟩
def b346:Book:=⟨Grid.plan346,x52000_38096,2845,1977094433,3001,6000,1092,0,62,870,32708609279225160073485629606424,54041066286024870,23744260309127552978367960⟩
theorem c346:b346.Checked:=⟨valid52000_38096,Grid.audit346.audit,drift90,tail52000,by decide+kernel⟩
def b347:Book:=⟨Grid.plan347,x52000_38096,2845,1977094433,3001,6000,1092,0,62,870,30234547567142912615449504581264,54041066286024870,21819296167710884797614928⟩
theorem c347:b347.Checked:=⟨valid52000_38096,Grid.audit347.audit,drift91,tail52000,by decide+kernel⟩
def b348:Book:=⟨Grid.plan348,x52000_38096,2845,1977094433,3001,6000,1092,0,62,870,27760485855060665157413379556104,54041066286024870,19394607450084155375458848⟩
theorem c348:b348.Checked:=⟨valid52000_38096,Grid.audit348.audit,drift92,tail52000,by decide+kernel⟩
def b349:Book:=⟨Grid.plan349,x52000_38096,2845,1977094433,3001,6000,1092,0,62,870,22812362430896170241341129505784,54041066286024870,14833043838179494251657024⟩
theorem c349:b349.Checked:=⟨valid52000_38096,Grid.audit349.audit,drift93,tail52000,by decide+kernel⟩
def b350:Book:=⟨Grid.plan350,x52000_38096,2845,1977094433,3001,6000,1092,0,62,870,20752145123091936215607375812856,54041066286024870,13709336201643687640632800⟩
theorem c350:b350.Checked:=⟨valid52000_38096,Grid.audit350.audit,drift94,tail52000,by decide+kernel⟩
def b351:Book:=⟨Grid.plan351,x52000_38096,2845,1977094433,3001,6000,1092,0,62,870,18691805606912417171851094994696,54041066286024870,13559744340282376209928032⟩
theorem c351:b351.Checked:=⟨valid52000_38096,Grid.audit351.audit,drift95,tail52000,by decide+kernel⟩
def b352:Book:=⟨Grid.plan352,x52000_38096,2845,1977094433,3001,6000,1092,0,62,870,16632909371665820486338680751380,54041066286024870,13564221964446042070873392⟩
theorem c352:b352.Checked:=⟨valid52000_38096,Grid.audit352.audit,drift96,tail52000,by decide+kernel⟩
def b353:Book:=⟨Grid.plan353,x52000_38096,2845,1977094433,3001,6000,1092,0,62,870,15437419982968571683609063454604,54041066286024870,14297495488495604203169280⟩
theorem c353:b353.Checked:=⟨valid52000_38096,Grid.audit353.audit,drift97,tail52000,by decide+kernel⟩
def b354:Book:=⟨Grid.plan354,x52000_38096,2845,1977094433,3001,6000,1092,0,62,870,14330172050479877482972951755696,54041066286024870,16233761577408379956466580⟩
theorem c354:b354.Checked:=⟨valid52000_38096,Grid.audit354.audit,drift98,tail52000,by decide+kernel⟩
def b355:Book:=⟨Grid.plan355,x52000_38096,2845,1977094433,3001,6000,1092,0,62,870,13495095572733750752189682032106,54041066286024870,17412854545945471307677704⟩
theorem c355:b355.Checked:=⟨valid52000_38096,Grid.audit355.audit,drift99,tail52000,by decide+kernel⟩
def b356:Book:=⟨Grid.plan356,x52000_38096,2845,1977094433,3001,6000,1092,0,62,870,12195609584901056331178015968822,54041066286024870,19863358067177807485572504⟩
theorem c356:b356.Checked:=⟨valid52000_38096,Grid.audit356.audit,drift100,tail52000,by decide+kernel⟩
def b357:Book:=⟨Grid.plan357,x52000_38096,2845,1977094433,3001,6000,1092,0,62,870,13648215476535075578092249401480,54041066286024870,21523875072797824467531840⟩
theorem c357:b357.Checked:=⟨valid52000_38096,Grid.audit357.audit,drift101,tail52000,by decide+kernel⟩
def b358:Book:=⟨Grid.plan358,x52000_38096,2845,1977094433,3001,6000,1092,0,62,870,13076501193376228795380734970342,54041066286024870,24506968874226021122743290⟩
theorem c358:b358.Checked:=⟨valid52000_38096,Grid.audit358.audit,drift102,tail52000,by decide+kernel⟩
def b359:Book:=⟨Grid.plan359,x52000_38096,2845,1977094433,3001,6000,1092,0,62,870,13061987155614586435117008692760,54041066286024870,26250587728193087874824064⟩
theorem c359:b359.Checked:=⟨valid52000_38096,Grid.audit359.audit,drift103,tail52000,by decide+kernel⟩
def b360:Book:=⟨Grid.plan360,x52000_38096,2845,1977094433,3001,6000,1092,0,62,870,13300564763359785256146936581724,54041066286024870,26490102154842315744272000⟩
theorem c360:b360.Checked:=⟨valid52000_38096,Grid.audit360.audit,drift104,tail52000,by decide+kernel⟩
def b361:Book:=⟨Grid.plan361,x52000_38096,2845,1977094433,3001,6000,1092,0,62,870,13490067339690966264519787072896,54041066286024870,27244664865823121106721128⟩
theorem c361:b361.Checked:=⟨valid52000_38096,Grid.audit361.audit,drift105,tail52000,by decide+kernel⟩
def b362:Book:=⟨Grid.plan362,x52000_38096,2845,1977094433,3001,6000,1092,0,62,870,13521861823759345828301921929458,54041066286024870,27100027679611024214967240⟩
theorem c362:b362.Checked:=⟨valid52000_38096,Grid.audit362.audit,drift106,tail52000,by decide+kernel⟩
def b363:Book:=⟨Grid.plan363,x52000_38096,2845,1977094433,3001,6000,1092,0,62,870,13542019803047598978014765512236,54041066286024870,26520435282190992739995840⟩
theorem c363:b363.Checked:=⟨valid52000_38096,Grid.audit363.audit,drift107,tail52000,by decide+kernel⟩
def b364:Book:=⟨Grid.plan364,x52000_38096,2845,1977094433,3001,6000,1092,0,62,1050,13564817530827727711233761922456,54041066286024870,26465409317478031849594880⟩
theorem c364:b364.Checked:=⟨valid52000_38096,Grid.audit364.audit,drift108,tail52000,by decide+kernel⟩
def b365:Book:=⟨Grid.plan365,x52000_38096,2845,1977094433,3001,6000,1092,0,62,1050,13804429256287730454606296192640,54041066286024870,27124265518750763649772800⟩
theorem c365:b365.Checked:=⟨valid52000_38096,Grid.audit365.audit,drift109,tail52000,by decide+kernel⟩
theorem col2_2:Column 1092 1211 0 62 870 1050 3001 6000:=
 ⟨(Row.extend 16 (Row.extend 7 (Row.extend 3 (Row.extend 1 (Row.single c336) (Row.extend 2 (Row.single c337) (Row.single c338))) (Row.extend 5 (Row.extend 4 (Row.single c339) (Row.single c340)) (Row.extend 6 (Row.single c341) (Row.single c342)))) (Row.extend 10 (Row.extend 8 (Row.single c343) (Row.extend 9 (Row.single c344) (Row.single c345))) (Row.extend 12 (Row.extend 11 (Row.single c346) (Row.single c347)) (Row.extend 14 (Row.single c348) (Row.single c349))))) (Row.extend 48 (Row.extend 24 (Row.extend 18 (Row.single c350) (Row.extend 20 (Row.single c351) (Row.single c352))) (Row.extend 32 (Row.extend 28 (Row.single c353) (Row.single c354)) (Row.extend 40 (Row.single c355) (Row.single c356)))) (Row.extend 68 (Row.extend 56 (Row.single c357) (Row.extend 64 (Row.single c358) (Row.single c359))) (Row.extend 76 (Row.extend 72 (Row.single c360) (Row.single c361)) (Row.extend 78 (Row.single c362) (Row.single c363)))))),
  (Row.extend 90 (Row.single c364) (Row.single c365))⟩
def b366:Book:=⟨Grid.plan366,x37000_27107,2025,1930319433,6001,11000,1092,0,62,960,7389787124146433594344138677492,13854749722921008,3747469412640914263501380⟩
theorem c366:b366.Checked:=⟨valid37000_27107,Grid.audit366.audit,drift110,tail37000,by decide+kernel⟩
def b367:Book:=⟨Grid.plan367,x37000_27107,2025,1930319433,6001,11000,1092,0,62,960,6638577374914308468231266411532,13854749722921008,3037815348255898587778816⟩
theorem c367:b367.Checked:=⟨valid37000_27107,Grid.audit367.audit,drift111,tail37000,by decide+kernel⟩
def b368:Book:=⟨Grid.plan368,x37000_27107,2025,1930319433,6001,11000,1092,0,62,960,6400747905042869455495685812308,13854749722921008,2838895139470677827487840⟩
theorem c368:b368.Checked:=⟨valid37000_27107,Grid.audit368.audit,drift112,tail37000,by decide+kernel⟩
def b369:Book:=⟨Grid.plan369,x37000_27107,2025,1930319433,6001,11000,1092,0,62,960,6162948969893333772690122300556,13854749722921008,3583621165687883979217880⟩
theorem c369:b369.Checked:=⟨valid37000_27107,Grid.audit369.audit,drift113,tail37000,by decide+kernel⟩
def b370:Book:=⟨Grid.plan370,x37000_27107,2025,1930319433,6001,11000,1092,0,62,960,5989303485462694272850459567476,13854749722921008,3889803711925025917215610⟩
theorem c370:b370.Checked:=⟨valid37000_27107,Grid.audit370.audit,drift114,tail37000,by decide+kernel⟩
def b371:Book:=⟨Grid.plan371,x37000_27107,2025,1930319433,6001,11000,1092,0,62,960,5815658001032054773010796834396,13854749722921008,4209013715919204932640460⟩
theorem c371:b371.Checked:=⟨valid37000_27107,Grid.audit371.audit,drift115,tail37000,by decide+kernel⟩
def b372:Book:=⟨Grid.plan372,x37000_27107,2025,1930319433,6001,11000,1092,0,62,960,4936080280918330621106088836148,13854749722921008,3431632673152965821093290⟩
theorem c372:b372.Checked:=⟨valid37000_27107,Grid.audit372.audit,drift116,tail37000,by decide+kernel⟩
def b373:Book:=⟨Grid.plan373,x37000_27107,2025,1930319433,6001,11000,1092,0,62,960,3690335654773471760603981593860,13854749722921008,2423120379708131439068580⟩
theorem c373:b373.Checked:=⟨valid37000_27107,Grid.audit373.audit,drift117,tail37000,by decide+kernel⟩
def b374:Book:=⟨Grid.plan374,x37000_27107,2025,1930319433,6001,11000,1092,0,62,960,2958205148971927576367551669968,13854749722921008,2345713912568746870768866⟩
theorem c374:b374.Checked:=⟨valid37000_27107,Grid.audit374.audit,drift118,tail37000,by decide+kernel⟩
def b375:Book:=⟨Grid.plan375,x37000_27107,2025,1930319433,6001,11000,1092,0,62,960,2745862321665395778283706729616,13854749722921008,2618714552379608106189912⟩
theorem c375:b375.Checked:=⟨valid37000_27107,Grid.audit375.audit,drift119,tail37000,by decide+kernel⟩
def b376:Book:=⟨Grid.plan376,x37000_27107,2025,1930319433,6001,11000,1092,0,62,960,2400793767958990924476781166628,13854749722921008,3147195802194737074142976⟩
theorem c376:b376.Checked:=⟨valid37000_27107,Grid.audit376.audit,drift120,tail37000,by decide+kernel⟩
def b377:Book:=⟨Grid.plan377,x37000_27107,2025,1930319433,6001,11000,1092,0,62,960,2169900965458036339214218009470,13854749722921008,3449920530676202584746048⟩
theorem c377:b377.Checked:=⟨valid37000_27107,Grid.audit377.audit,drift121,tail37000,by decide+kernel⟩
def b378:Book:=⟨Grid.plan378,x37000_27107,2025,1930319433,6001,11000,1092,0,62,960,2428388620326723493292158202796,13854749722921008,3842710986013430980481056⟩
theorem c378:b378.Checked:=⟨valid37000_27107,Grid.audit378.audit,drift122,tail37000,by decide+kernel⟩
def b379:Book:=⟨Grid.plan379,x37000_27107,2025,1930319433,6001,11000,1092,0,62,960,2326826176518722259877950474864,13854749722921008,4256390032238082350055768⟩
theorem c379:b379.Checked:=⟨valid37000_27107,Grid.audit379.audit,drift123,tail37000,by decide+kernel⟩
def b380:Book:=⟨Grid.plan380,x37000_27107,2025,1930319433,6001,11000,1092,0,62,960,2324346086704611361961478759768,13854749722921008,4730285784574156729457700⟩
theorem c380:b380.Checked:=⟨valid37000_27107,Grid.audit380.audit,drift124,tail37000,by decide+kernel⟩
def b381:Book:=⟨Grid.plan381,x37000_27107,2025,1930319433,6001,11000,1092,0,62,960,2400557773253023379848157142408,13854749722921008,4830825218893443504888000⟩
theorem c381:b381.Checked:=⟨valid37000_27107,Grid.audit381.audit,drift125,tail37000,by decide+kernel⟩
def b382:Book:=⟨Grid.plan382,x37000_27107,2025,1930319433,6001,11000,1092,0,62,1050,2413915855509759785029820548548,13854749722921008,4721715670823837965454700⟩
theorem c382:b382.Checked:=⟨valid37000_27107,Grid.audit382.audit,drift126,tail37000,by decide+kernel⟩
def b383:Book:=⟨Grid.plan383,x37000_27107,2025,1930319433,6001,11000,1092,0,62,1050,2456631235615566632036168659968,13854749722921008,4714986967458355464668400⟩
theorem c383:b383.Checked:=⟨valid37000_27107,Grid.audit383.audit,drift127,tail37000,by decide+kernel⟩
theorem col3_2:Column 1092 1211 0 62 960 1050 6001 11000:=
 ⟨(Row.extend 20 (Row.extend 8 (Row.extend 4 (Row.extend 2 (Row.single c366) (Row.single c367)) (Row.extend 6 (Row.single c368) (Row.single c369))) (Row.extend 12 (Row.extend 10 (Row.single c370) (Row.single c371)) (Row.extend 16 (Row.single c372) (Row.single c373)))) (Row.extend 48 (Row.extend 32 (Row.extend 24 (Row.single c374) (Row.single c375)) (Row.extend 40 (Row.single c376) (Row.single c377))) (Row.extend 64 (Row.extend 56 (Row.single c378) (Row.single c379)) (Row.extend 72 (Row.single c380) (Row.single c381))))),
  (Row.extend 90 (Row.single c382) (Row.single c383))⟩
theorem rootLane:Lane 1092 1211 0 62 false:=⟨col0_2,col1_2,col2_2,col3_2⟩
noncomputable section
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open scoped Classical
variable{g:Decoders}{s:K}{U₀:Finset K}{h m:ℕ}
variable{r:I→K}{B₀ V:Polynomial K}{f:Decoders}{a:ℕ}

theorem root_price(hl:1092≤h)(hu:h≤1211)(hm:m<907)
  (ch:Chord r g U₀ B₀ V f a s)(agree:∀z∈U₀,178305≤(marks r (g z)).card)
  (he:(a+968≤B₀.natDegree∧968≤B₀.natDegree+a) ∧
   h≤B₀.natDegree+a∧B₀.natDegree≤a+h)
  (lif:∀C τ:ℕ,2*h+m≤C→ C≤τ→47284+h≤τ+2*m→HasMixedLift g s U₀ h τ C):
  Price5 g s U₀ h m:=by
 intro P F H Γ d hs hx hy ha ha' hb hb' on₀ law graph light
 rw[show mainBand h m=false by unfold mainBand;exact decide_eq_false (by omega)]
 have top:h≤5526:=by omega
 exact rootLane.price (show 1038≤h by omega) hl hu (Nat.zero_le m) (by omega) (by omega)
  hx hy ha ha' hb hb' on₀ (samples72 ch agree he (by omega) top hs)
  (weight_nn72 h) (weight_ceiling top) hs ch agree he lif law graph light (weight_rate h).le
end

end Iris71.Geo.Radial.Quintic.Catalog
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
set_option backward.isDefEq.respectTransparency false
open Finset Settlement Iris71.Dual
open scoped Classical
variable{ι:Type}{I:Finset ι}{r:ι→Dual.Entry}{s:Scheme}
set_option maxHeartbeats 3400000
set_option maxRecDepth 35000
def spare(k:ℕ):=(lane k).all fun i=>decide (100000000≤(fees k i).main)
theorem spare_value{k:ℕ}(hk:k≤4){i:Bin}(hi:i∈lane k):1≤value (fees k i).main:=by
 have h:spare k=true:=by interval_cases k<;>decide+kernel
 have hv:100000000≤(fees k i).main:=of_decide_eq_true (List.all_eq_true.mp h i hi)
 exact(show(1:ℚ)≤value 100000000 by norm_num[value,rat]).trans (Dual.val_le.mpr hv)

theorem combined{upper:ℕ}{x:ℚ}{y:ℕ}(hc:s.Covers I r)
  (h₀:1≤value s.main)(hx:0≤x)
  (hq:(∑i∈I,(r i).Q)+x≤rat 200 upper)
  (hl:(∑i∈I,(s.lots.map (fun a=>a.collect (r i))).sum)≤budget y):
  (∑i∈I,(r i).N)+x≤budget (s.main*upper*500000+y):=by
 have hu:=sum_le_sum hc.2
 unfold Scheme.charge at hu
 rw[sum_add_distrib,←mul_sum] at hu
 have hh:=mul_le_mul_of_nonneg_left hq (show 0≤value s.main from Dual.val_nn s.main)
 have he:=mul_le_mul_of_nonneg_right h₀ hx
 have hy:value s.main*rat 200 upper+budget y=budget (s.main*upper*500000+y):=by
  unfold budget value rat;push_cast;ring
 rw[←hy]
 linarith only[hu,hh,he,hl]

theorem weighted{k M e:ℕ}{i j:Bin}{card:ℕ}{x:ℚ}
  (hk:k≤4)(hi:i∈lane k)(hj:j∈lane k)(hadj:i=j∨i.hi=j.lo)
  (hs:(mkFrame M e i j).safe (price k i))(ok:testWindow k M e=true)
  (hc:(fees k i).Covers I r)
  (hx:0≤x)(hq:(∑a∈I,(r a).Q)+x≤rat 200 i.hi)
  (loss:(card:ℚ)/scale≤(∑a∈I,(r a).N)+x+(mkFrame M e i j).bill ∨
   ((card:ℚ)/scale≤(∑a∈I,(r a).N)+x+wide (mkFrame M e i j)) ∧
   (∀b∈(fees k i).lots,b.Trim (group k i) I r)):
  card<264940000000000000:=by
 have hv:=verified k hk i hi
 simp only[Scheme.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hv
 have hu (y:ℕ):=combined (y:=y) hc (spare_value hk hi) hx hq
 apply(Nat.cast_lt (α:=ℚ)).mp
 push_cast
 rcases loss with he|⟨he,ht⟩
 · obtain⟨_,_,_,_,_,_,_,_,_,_,hb⟩:=hs
   have hr:(∑a∈I,(r a).N)+x≤budget (price k i):=by
    rw[←hv.1]
    exact hu _ (Scheme.total_lots hc.1 hv.2)
   unfold budget at hr
   unfold Settlement.scale at he
   linarith only[hr,hb,he]
 have hw:=adjust_of_test ok hi hj hadj
 have hr:(∑a∈I,(r a).N)+x≤budget ((fees k i).thin (group k i) i.hi):=
  hu _ (lots_trim hc.1 hv.2 ht)
 unfold adjust at hw
 unfold Settlement.scale at he
 linarith only[hr,he,hw]
end Iris71.Certificate.Corridor.Auction
end
noncomputable section
namespace Iris71.Certificate.Corridor.Section
set_option backward.isDefEq.respectTransparency false
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Atlas71.Last
open MvPolynomial (degreeOf pderiv)
open scoped Classical
variable{N:Net Ω (Fin 5)}{G C M d b₁:ℕ}{E z b t:ℚ}{rows:Layers (value M)}
variable{g:Decoders}{w₀:K}{Γ Δ:Finset K}{cut:K→Ideal R}
variable{A₀:Finset (Ideal R)}{φ:Ideal R→R}{P:Ideal R}
variable{r:I→K}{B₁ V₁:Polynomial K}{a:ℕ}{F:R}
local notation "unitC" => Atlas71.Physical.factor
local notation "whole" => AlgHom.id Ω R
variable{τ:ℚ}{z₀:K}{J:Ideal R}
open Settlement Auction
variable{i j:Bin}{h e f k:ℕ}{L:Layers (value M)}
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
def remain(price:ℚ)(N:Net Ω (Fin 5))(C:ℕ)(i:Bin)(Γ:Finset K)(cut:K→Ideal R)(count:ℚ):Prop:=
 ((keepOnly N C i Γ cut).card:ℚ)≤count*scale+(jobs N C i Γ cut+price*scale)

variable{ls:List Bin}{limit:ℕ}
theorem Assignment.balance(sel:Assignment N C (gateTime j) g w₀ Γ cut)
  (s:Selection N G C ((e:ℚ)/1000) L f ls i j)
  (hs:(mkFrame M e i j).safe limit)(ok:checkList ls M e=true)
  (u:Ruling.Tuned.Agreement g w₀ Γ h)(hh:Span72 h)(hn:264940000000000000=Γ.card)
  {count price:ℚ}(short:remain price N C i Γ cut count)
  (hp:price≤(mkFrame M e i j).fixedCharge):
  (Γ.card:ℚ)/scale≤count+spill Γ cut (e/1000)+(mkFrame M e i j).bill ∨
   (TagShadow N C (gateTime j) (304/100) ∧
    (Γ.card:ℚ)/scale≤count+spill Γ cut (e/1000)+Auction.wide (mkFrame M e i j)):=by
 let d:=mkFrame M e i j
 have h₁:=sel.lines s.survey hs u hh
 have h₂:=sel.surfaces s hs ok u hh hn
 have summary (r:ℚ) (hr:d.trim≤r) (ht:TagShadow N C (gateTime j) (304/100)→ceilingFee d≤r):
   (Γ.card:ℚ)/scale≤count+spill Γ cut (e/1000)+(d.bill-d.trim+r):=by
  have charge:=cost_bound s hs ok sel u hh hn r hr ht
  have cover:=sel.cover i
  change _≤paid d+r at charge
  rw[div_le_iff₀ Frame.scale_pos] at charge ⊢
  rw[add_mul,add_mul]
  unfold remain at short
  unfold paid at charge
  unfold Frame.bill
  change _≤(spill Γ cut (e/1000)+d.irregular)*scale at h₂
  have hx:price*scale≤d.fixedCharge*scale:=mul_le_mul_of_nonneg_right hp Frame.scale_pos.le
  linarith only[charge,short,cover,h₁,h₂,hx]
 by_cases h₀:TagShadow N C (gateTime j) (304/100)
 · exact Or.inr ⟨h₀,summary _ (le_max_left _ _) (fun _=>le_rfl)⟩
 have hl:=summary d.trim le_rfl (fun ht=>(h₀ ht).elim)
 rw[sub_add_cancel] at hl
 exact Or.inl hl

structure Report(N:Net Ω (Fin 5)) (C e k:ℕ) (i j:Bin) (Γ:Finset K) (cut:K→Ideal R) where
 kept:Finset K
 sub:kept⊆keepOnly N C i Γ cut
 pick:Ideal R→Dual.Family
 debit:remain (940/1000) N C i Γ cut (∑P∈sponsors N C i kept cut,(registerRow N C i (e/1000) kept cut pick P).N)
 grid:∀a∈(fees k i).lots,GridBound (sponsors N C i kept cut) (registerRow N C i (e/1000) kept cut pick) a
 quotes:∀P∈sponsors N C i kept cut, ∃x:Quote,
  x.Applies (registerRow N C i (e/1000) kept cut pick P)∧10000000000000000≤x.score (fees k i)
 trim:TagShadow N C (gateTime j) (304/100)→ ∀a∈(fees k i).lots,
  a.Trim (group k i) (sponsors N C i kept cut) (registerRow N C i (e/1000) kept cut pick)

theorem Report.bound(r:Report N C e k i j Γ cut)(sel:Assignment N C (gateTime j) g w₀ Γ cut)
  (s:Selection N G C ((e:ℚ)/1000) L f (lane k) i j)
  (hs:(mkFrame M e i j).safe (price k i))(ok:check k M e=true)
  (hk:k≤4)(hw:testWindow k M e=true)
  (u:Ruling.Tuned.Agreement g w₀ Γ h)(hh:Span72 h)(hn:264940000000000000=Γ.card):False:=by
 have ht:median<value i.stop:=lt_of_eq_of_lt
  (show median=mid by norm_num[median,mid,value,rat]) hs.2.2.1
 have keep:=sel.keep ht
 have reg:Regular N C i j g w₀ Γ r.kept cut:=
  ⟨sel,ht,r.sub.trans keep.sub,fun z hz=>keep.ok z (r.sub hz)⟩
 have hv:=verified k hk i s.located.row
 have cover:(fees k i).Covers (sponsors N C i r.kept cut) (registerRow N C i (e/1000) r.kept cut r.pick):=by
  constructor
  · intro b hb
    obtain⟨n,w,ℓ,lo,hi,hg,hm,hc⟩:=r.grid b hb
    exact Lot.of_grid hg hm hc
  intro b hb
  obtain⟨x,hx,hc⟩:=r.quotes b hb
  exact Quote.charge hx hv hc
 obtain⟨hx,hq⟩:=reg.net_credit s
 rw[←reg.credit_total _ r.pick] at hq
 apply hn.le.not_gt
 apply weighted hk s.located.row s.located.chosen s.located.adjacent hs hw cover hx hq.le
 rcases sel.balance s hs ok u hh hn r.debit
  (by unfold Frame.fixedCharge;split<;>norm_num) with h|⟨tag,h⟩
 · exact Or.inl h
 exact Or.inr ⟨h,r.trim tag⟩
end Iris71.Certificate.Corridor.Section
end
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Atlas71.Multi Iris71 Iris71.Geo Iris71.Geo.Radial.Quintic
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Corridor.Section
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable{g f:Decoders}{w:K}{t:Finset K}{r:I→K}
variable{B V:Polynomial K}{a h m:ℕ}
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
def Reported72:Prop:=
 ∀{g w t h m N rows i j},Scene g w t h m N rows i j →
  ∀cut,Assignment N ((panel h m).cost h*1000) (gateTime j) g w t cut →
  Nonempty (Report N ((panel h m).cost h*1000) (panel h m).slope (band h m) i j t cut)

theorem exclude_reported_at(hcol:Reported72)(c:Chord r g t B V f a w)
  (hn:264940000000000000=t.card)
  (agree:∀z∈t,178305≤(marks r (g z)).card)
  (hl:1038≤h)(hu:h≤5526)(he:(a+968≤B.natDegree∧968≤B.natDegree+a)∧h≤B.natDegree+a∧B.natDegree≤a+h)
  (hm:m≤h)(pr:Catalog.Price5 g w t h m∧CommonLift g w t h m):False:=by
 have hd:=passage_at (by omega) hu c agree he hm pr.2
 obtain⟨hk,N,L,i,j,hw,hf,hz⟩:=open_five hd
 have scene:Scene g w t h m N L i j:=
  ⟨⟨r,B,V,f,a,c,agree,he⟩,hn,by omega,hu,hm,pr,hw,hz⟩
 obtain⟨cut,sel⟩:=scene.assignment
 obtain⟨ledger⟩:=hcol scene cut sel
 exact ledger.bound sel hw hf (certified h m) hk (adjusted h m (by omega)) scene.data ⟨by omega,hu⟩ hn

/-- The part of the upper interval left after the four non-peak panels.
The same index supplies both price bounds and the mixed layer estimate. -/
def Peak7114:Prop:=
 ∃(g:Decoders) (w:K) (t:Finset K) (h m:ℕ),
  Iris71.Geo.Ruling.Tuned.Agreement g w t h∧264940000000000000=t.card ∧
  1043≤h∧h≤1211∧801≤ m∧m≤h ∧
  Catalog.Tight5 g w t h m∧Iris71.Geo.Radial.Sextic.Catalog.Price6 g w t h m ∧
  (∀C τ:ℕ,2*h+m≤C→ C≤τ→47236+h≤τ+2*m→ Atlas71.Lift.HasMixedLift g w t h τ C) ∧
  View.PeakPicked g w t h peak7114

private theorem coast_layer_index{h m:ℕ}{lift:ℕ→ℕ→ Prop}
  (hit:1043≤h∧801≤ m)(hm:m≤h)
  (l:∀C τ:ℕ,2*h+m≤C→ C≤τ→47236+h≤τ+2*m→lift C τ):
  ∃j≤h,825≤j∧(∀C τ:ℕ,2*h+j≤C→ C≤τ→47284+h≤τ+2*j→lift C τ):=by
 let j:=min h (m+24)
 have hj:j≤h:=min_le_left ..
 have heq:m≤j∧j≤ m+24:=by unfold j;omega
 have hj0:825≤j:=by unfold j;omega
 exact⟨j,hj,hj0,fun C τ h₁ h₂ h₃=>l C τ (by omega) h₂ (by omega)⟩

open Atlas71.Lift.Mixed7112
open Koala73.Slices.Orbit.Paired7101 (extAt extdeg)

/-- The remaining chords after testing all admissible trims. -/
def Rest7117:Prop:=
 ∃(g:Decoders) (w:K) (t:Finset K)
  (r:I→K)(B V:Polynomial K)(f:Decoders)(a:ℕ),
  Chord r g t B V f a w∧264940000000000000=t.card ∧
  (∀z∈t,178305≤(marks r (g z)).card) ∧
  a+981≤B.natDegree∧B.natDegree+a≤1042

private theorem coast_at(c:Chord r g t B V f a w)
  (hn:264940000000000000=t.card)
  (agree:∀z∈t,178305≤(marks r (g z)).card)
  (hl:1043≤h)(ht:h≤1211)
  (he:(a+968≤B.natDegree∧968≤B.natDegree+a)∧h≤B.natDegree+a∧B.natDegree≤a+h)
  (hm:m≤h)(hs:801≤ m)
  (lift:∀C τ:ℕ,2*h+m≤C→ C≤τ→47236+h≤τ+2*m→ Atlas71.Lift.HasMixedLift g w t h τ C):
  Peak7114:=by
 obtain⟨h5,h6⟩:=coast_prices hl ht hm hs c agree he lift
 obtain⟨j,hj,hj0,layer⟩:=coast_layer_index
  (lift:=fun C τ=>Atlas71.Lift.HasMixedLift g w t h τ C) ⟨hl,hs⟩ hm lift
 have ok:peak7114.matches h j:=by simp[Panel.matches,peak7114];omega
 obtain⟨nh,U,u⟩:=Panel.obtain_layer peak_valid ok hj c agree he layer
 have view:View peak7114 h j nh:=⟨peak_valid,ok,Donor.hi u⟩
 exact⟨g,w,t,h,m,⟨r,B,V,f,a,c,agree,he⟩,hn,hl,ht,hs,hm,h5,h6,lift,view.selectPeak u⟩

set_option maxHeartbeats 5000000 in
theorem cap1042(hcol:Reported72)(c:Chord r g t B V f a w)
  (hn:264940000000000000=t.card)
  (agree:∀z∈t,178305≤(marks r (g z)).card)
  (lo:a+981≤B.natDegree)(hi:B.natDegree≤a+5526)
  (clear:¬ 1212≤B.natDegree+a)
  (sparse:1043≤B.natDegree+a→distinctRoots B<801):
  B.natDegree+a≤1042:=by
 let h:=B.natDegree-a
 have hf:a+h=B.natDegree:=by unfold h;omega
 have cap:B.natDegree+a≤1042:=by
  by_contra! top
  let k:=B.natDegree+a
  let n:=B.natDegree
  have hk:1038≤k:=by unfold k;omega
  have ht:k≤1211:=by unfold k;omega
  have hk':k≤B.natDegree+a:=by unfold k;omega
  have hnk:n≤k:=by unfold n k;omega
  have hab:B.natDegree+k≤a+2*n:=by unfold n;omega
  have ek:(a+968≤B.natDegree∧968≤B.natDegree+a) ∧
    k≤B.natDegree+a∧B.natDegree≤a+k:=by unfold k;omega
  obtain⟨J,hJ,hD,hB,hroots⟩:=trim_distinct (extAt 0 B) n (by rw[extdeg])
  obtain⟨_,_,_,_,_,_,hp,lp⟩:=lift_with_distinct_trim (h:=k) c J hJ hD hB
   (by omega) hnk (by unfold n;omega) hab (by omega)
  let l:=J.roots.toFinset.card
  let j:=n+2*l-2*k
  have htight:l≤distinctRoots B:=by unfold l distinctRoots;rw[hroots];exact min_le_right ..
  have hjl:j≤l:=by have:l≤n:=hp;unfold j;omega
  have small:distinctRoots B<801:=sparse top
  have cheap:2*k≥2*distinctRoots B+363:=by unfold k;omega
  have hj:j+363≤k:=by unfold j;omega
  have fit:j<793:=by omega
  have lift:∀C τ:ℕ,2*k+j≤C→ C≤τ→47284+k≤τ+2*j →
    Atlas71.Lift.HasMixedLift g w t k τ C:=by
   intro C τ hC ht' he'
   have hcalc:n+2*l≤2*k+j:=by unfold j;omega
   exact lp C τ (by omega) (hcalc.trans hC) ht' (by change 47236+k≤τ+2*l;omega)
  have pr:Catalog.Price5 g w t k j:=Catalog.Low.root_price hk ht fit hj c agree ek lift
  exact exclude_reported_at (m:=j) hcol c hn agree hk (by omega) ek (by omega) ⟨pr,.inr (.inl ⟨fit,hj⟩),lift⟩

 exact cap

theorem reduce_peak(hcol:Reported72)(c:Chord r g t B V f a w)
  (hn:264940000000000000=t.card)
  (agree:∀z∈t,178305≤(marks r (g z)).card)
  (lo:a+981≤B.natDegree)(hi:B.natDegree≤a+5526):Peak7114∨Rest7117:=by
 let h:=B.natDegree-a
 have hl:981≤h:=by unfold h;omega
 have hu:h≤5526:=by unfold h;omega
 have he:(a+968≤B.natDegree∧968≤B.natDegree+a)∧h≤B.natDegree+a∧B.natDegree≤a+h:=
  by unfold h;omega
 have hf:a+h=B.natDegree:=by unfold h;omega
 by_cases clear:1212≤B.natDegree+a
 · let k:=max 1212 h
   have hk:1212≤k:=le_max_left ..
   have hk':k≤5526:=by unfold k;omega
   have he':(a+968≤B.natDegree∧968≤B.natDegree+a)∧k≤B.natDegree+a∧B.natDegree≤a+k:=
    by unfold k;omega
   obtain⟨m,hm,h5,lift⟩:=quintic_prices (h:=k) (by omega) hk' c agree he'
   exact(exclude_reported_at hcol c hn agree (by omega) hk' he' hm ⟨h5,.inl hk,lift⟩).elim
 by_cases win:Peak7114
 · exact .inl win
 have sparse:1043≤B.natDegree+a→distinctRoots B<801:=by
  intro top
  let k:=max 1043 h
  let n:=min k B.natDegree
  have hk:1043≤k:=le_max_left ..
  have ht:k≤1211:=by unfold k;omega
  have hk':k≤B.natDegree+a:=by unfold k;omega
  have hnk:n≤k:=min_le_left ..
  have base:801≤n:=by unfold n;omega
  have hab:B.natDegree+k≤a+2*n:=by unfold n k;omega
  have ek:(a+968≤B.natDegree∧968≤B.natDegree+a) ∧
    k≤B.natDegree+a∧B.natDegree≤a+k:=by unfold k;omega
  obtain⟨J,hJ,hD,hB,hroots⟩:=trim_distinct (extAt 0 B) n (by rw[extdeg];exact min_le_right ..)
  obtain⟨_,_,_,_,_,_,hp,lp⟩:=lift_with_distinct_trim (h:=k) c J hJ hD hB
   (by omega) hnk (by omega) hab (by omega)
  by_contra! large
  unfold distinctRoots at large
  have hp':801≤J.roots.toFinset.card:=by rw[hroots];omega
  apply win
  apply coast_at c hn agree hk ht ek (hp.trans hnk) hp'
  intro cost tau c0 c1 c2
  exact lp cost tau (by omega) (by omega) c1 c2
 exact .inr ⟨g,w,t,r,B,V,f,a,c,hn,agree,lo,
  cap1042 hcol c hn agree lo hi clear sparse⟩

theorem exclude_reported(hcol:Reported72)(c:Chord r g t B V f a w)
  (hn:264940000000000000=t.card)
  (agree:∀z∈t,178305≤(marks r (g z)).card)
  (lo:a+1212≤B.natDegree)(hi:B.natDegree≤a+5526):False:=by
 let h:=B.natDegree-a
 have hl:1212≤h:=by unfold h;omega
 have hu:h≤5526:=by unfold h;omega
 have he:(a+968≤B.natDegree∧968≤B.natDegree+a)∧h≤B.natDegree+a∧B.natDegree≤a+h:=by unfold h;omega
 obtain⟨m,hm,pr,hd⟩:=passage hl hu c agree he
 obtain⟨hk,N,L,i,j,hw,hf,hz⟩:=open_five hd
 have scene:Scene g w t h m N L i j:=
  ⟨⟨r,B,V,f,a,c,agree,he⟩,hn,by omega,hu,hm,pr,hw,hz⟩
 obtain⟨cut,sel⟩:=scene.assignment
 obtain⟨ledger⟩:=hcol scene cut sel
 exact ledger.bound sel hw hf (certified h m) hk (adjusted h m (by omega)) scene.data ⟨by omega,hu⟩ hn
end Atlas71.Physical.Mixed.Numeric
end
