import ProximityPrize.SubmissionLower.EntrySharedRank
import ProximityPrize.SubmissionLower.EntryPlainFloor
import ProximityPrize.SubmissionLower.CroppedDifference
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
section
variable{P:ℕ→MvPolynomial Coord E→ Prop}{N l:ℕ}{f κ ε σ σ₁ σ₂:ℚ}
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
namespace Supply
def matched(h:Supply T y a w N P σ)(H D:MvPolynomial Coord E)
  (r L:ℕ):=
 ∑j∈range N, ∑i∈range (min (j+1) (depthBound a r 0 L)),
  partAt H D (h.spaces j) (j+1) 0 i

def Billed(h:Supply T y a w N P σ)(H D:MvPolynomial Coord E)
  (b u r t:ℕ)(q:ℚ):Prop:=
 ∃L:ℕ,0<L∧L≤b∧(occupancy a w b u r t 0 N:ℚ)+h.matched H D r L<q

theorem pair(h:Supply T y a w N P σ)(hd:TypeCap D r t)(hh:TypeCap H b u)
  (hx:h.Billed D 1 r t 0 0 σ₁)(hy:h.Billed H D b u r t σ₂)
  (hal:σ₁+σ₂≤σ+occupancy a w r t 0 0 0 N):False:=by
 obtain⟨M,hM,hm,hx⟩:=hx
 obtain⟨L,hL,hl,hy⟩:=hy
 have ha:(∑j∈range N,finrank E (h.spaces j)) ≤
   occupancy a w b u r t 0 N+h.matched H D r L+h.matched D 1 0 M:=by
  unfold occupancy matched
  rw[←sum_add_distrib,←sum_add_distrib]
  exact sum_le_sum fun j hj=>(h.proper j (mem_range.mp hj)).rank_double hd hh hL hl hM hm
 have hh':=h.lower.trans (Nat.cast_le (α:=ℚ) |>.mpr ha)
 rw[Nat.cast_add,Nat.cast_add] at hh'
 linarith only[hx,hy,hh',hal]

variable(h:Supply T y a w N P σ)
include h
theorem thin_part_sum[Infinite E]{L:ℕ}(hl:0<L)(hb:L≤b)
  (hd:ThinTested B H b u l S y e f κ)
  (hp:Prior D T y a w r t 0∨TypeCap D r t)(hS:S⊆T)(hD:∀x∈S,eval (y x) D≠0)
  (hm:ThinMargin B b u l a w S.card f κ ε)
  (hS₀:S.Nonempty)(hh:0<strength B l b u)(hj:j<N):
  (↑(∑i∈range (min (j+1) (depthBound a r 0 L)),
   partAt H D (h.spaces j) (j+1) 0 i):ℚ) ≤
   ∑i∈range (min (j+1) (depthBound a r 0 L)),
    meanCell (strength B l b u) (charge B l b u b u) (charge B l b u r t)
     (center B l b u a w r t 0 ε) (density f S.card) S e i (j+1):=by
 rw[Nat.cast_sum]
 refine sum_le_sum fun i _=> ?_
 have hs:(0:ℚ)<S.card:=Nat.cast_pos.mpr (card_pos.mpr hS₀)
 have hdens:density f S.card*meanDebt S e i (j+1) =
   (720/f)*((∑x∈S,((j+1)-i*e x)*e x:ℕ):ℚ):=by
  unfold density meanDebt debt
  rw[←Nat.cast_sum]
  field_simp
 unfold meanCell scaled center
 rw[hdens,le_div_iff₀ (by positivity),mul_comm]
 rcases hp with hp|hp
 · exact hd.residual_bound hm hp (h.proper j hj) hS hD i
 · exact hd.residual_double hm hp (h.proper j hj) hS hD i

theorem thin_part_bill[Infinite E]{L:ℕ}(hl:0<L)(hb:L≤b)(hn:N≤144500)
  (hd:ThinTested B H b u l S y e f κ)
  (hp:Prior D T y a w r t 0∨TypeCap D r t)(hS:S⊆T)(hD:∀x∈S,eval (y x) D≠0)
  (hm:ThinMargin B b u l a w S.card f κ ε)
  (hS₀:S.Nonempty)(hh:0<strength B l b u):
  (h.matched H D r L:ℚ) ≤
   meanBill (strength B l b u) (charge B l b u b u) (charge B l b u r t)
    (center B l b u a w r t 0 ε) (density f S.card) (depthBound a r 0 L) S e:=by
 have h₀:=sum_le_sum (s:=range N) fun j hj=>
  h.thin_part_sum hl hb hd hp hS hD hm hS₀ hh (mem_range.mp hj)
 rw[←Nat.cast_sum] at h₀
 have h₁:=triangle_trim
  (meanCell (strength B l b u) (charge B l b u b u) (charge B l b u r t)
   (center B l b u a w r t 0 ε) (density f S.card) S e)
  (fun i j=>scaled_pos ..) N (depthBound a r 0 L) hn
 exact h₀.trans h₁

theorem coupled_part_sum[Infinite E]{L:ℕ}(hl:0<L)(hb:L≤b)
  (hd:CoupledTested B H b u l S y e f κ)
  (hp:Prior D T y a w r t 0∨TypeCap D r t)(hS:S⊆T)(hD:∀x∈S,eval (y x) D≠0)
  (hm:CoupledMargin B b u l a w S.card f κ ε)
  (hS₀:S.Nonempty)(hh:0<strength B l b u)(hj:j<N):
  (↑(∑i∈range (min (j+1) (depthBound a r 0 L)),
   partAt H D (h.spaces j) (j+1) 0 i):ℚ) ≤
   ∑i∈range (min (j+1) (depthBound a r 0 L)),
    meanCell (strength B l b u) (charge B l b u b u) (charge B l b u r t)
     (center B l b u a w r t 0 ε) (density f S.card) S e i (j+1):=by
 rw[Nat.cast_sum]
 refine sum_le_sum fun i _=> ?_
 have hs:(0:ℚ)<S.card:=Nat.cast_pos.mpr (card_pos.mpr hS₀)
 have hdens:density f S.card*meanDebt S e i (j+1) =
   (720/f)*((∑x∈S,((j+1)-i*e x)*e x:ℕ):ℚ):=by
  unfold density meanDebt debt
  rw[←Nat.cast_sum]
  field_simp
 unfold meanCell scaled center
 rw[hdens,le_div_iff₀ (by positivity),mul_comm]
 rcases hp with hp|hp
 · exact hd.residual_bound hm hp (h.proper j hj) hS hD i
 · exact hd.residual_double hm hp (h.proper j hj) hS hD i

theorem coupled_part_bill[Infinite E]{L:ℕ}(hl:0<L)(hb:L≤b)(hn:N≤144500)
  (hd:CoupledTested B H b u l S y e f κ)
  (hp:Prior D T y a w r t 0∨TypeCap D r t)(hS:S⊆T)(hD:∀x∈S,eval (y x) D≠0)
  (hm:CoupledMargin B b u l a w S.card f κ ε)
  (hS₀:S.Nonempty)(hh:0<strength B l b u):
  (h.matched H D r L:ℚ) ≤
   meanBill (strength B l b u) (charge B l b u b u) (charge B l b u r t)
    (center B l b u a w r t 0 ε) (density f S.card) (depthBound a r 0 L) S e:=by
 have h₀:=sum_le_sum (s:=range N) fun j hj=>
  h.coupled_part_sum hl hb hd hp hS hD hm hS₀ hh (mem_range.mp hj)
 rw[←Nat.cast_sum] at h₀
 have h₁:=triangle_trim
  (meanCell (strength B l b u) (charge B l b u b u) (charge B l b u r t)
   (center B l b u a w r t 0 ε) (density f S.card) S e)
  (fun i j=>scaled_pos ..) N (depthBound a r 0 L) hn
 exact h₀.trans h₁

end Supply
end
section
variable{s κ ε τ f σ ρ₀:ℚ}{l:ℕ}{P:ℕ→MvPolynomial Coord E→ Prop}
 [Infinite E]
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
section
theorem ThinGate.bill{L₀:ℕ}(h:ThinGate a w b u r t 0 n m L₀ s f κ ε τ σ)
  (hh:Supply T y a w a P ρ₀)(hp:Prior D T y a w r t 0∨TypeCap D r t)
  (he:0<ε)(hτ:0≤τ)(hm:b≤ m)(hl₀:0<L₀)(hb₀:L₀≤b)
  (hg:ThinGauge B b u l s)
  (ht:ThinTested B H b u l S y e f κ)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0):hh.Billed H D b u r t σ:=by
 subst n
 have h₀:0<strength B l b u:=hg.volume_eq.symm ▸ h.pos
 have h₁:=hh.thin_part_bill hl₀ hb₀ h.size ht hp hS hD (h.fit hg hτ he) hS' h₀
 have h₂:=h.valid S e hS' (fun x hx=>
  ⟨ht.positive x hx,(ht.orders x hx).upper.trans (le_trans (by
   have hd:=ht.model.degree
   rw[hg.first,one_weight] at hd
   exact hd.le) hm)⟩) ht.budget
 simp only[center,hg.volume_eq,hg.mixed_eq] at h₁
 exact⟨L₀,hl₀,hb₀,lt_of_le_of_lt (add_le_add le_rfl h₁) h₂⟩

theorem ThinLicensed.bill(h:ThinLicensed a w b u r t 0 n f σ)
  (hh:Supply T y a w a P ρ₀)(hp:Prior D T y a w r t 0∨TypeCap D r t)
  (hH:TypeCap H b u)(hi:3∈H.vars)(hd:pderiv 3 H≠0)
  (ha:Accessible (Ideal.span {H}))(hf:0<f)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0)
  (hX:∀x∈S,eval (y x) H=0)
  (hc:∀{B:Box Coord}{l:ℕ}{s:ℚ},ThinGauge B b u l s →
   ∀e:J→ℕ,(∀x∈S,H∈thick (y x) (e x))→0 < ∑x∈S,e x →
    B.Scene H S y e (f/(l:ℚ)^2) (194000/(l:ℚ))):hh.Billed H D b u r t σ:=by
 obtain⟨B,l,m,L₀,s,κ,ε,τ,hm,hl₀,hb₀,hε,hτ,hg,ha'⟩:=h
 choose e he using fun x=>Exact.of_ne (y x) hH.prime.ne_zero
 have hv (x) (hx:x∈S):0<e x:=(he x).vanishes.mp (hX x hx)
 have hsum:0 < ∑x∈S,e x:=sum_pos hv hS'
 have ht:ThinTested B H b u l S y e f κ:=
  ⟨hH.model hg.toRoom,ha,hd,hg.speed.pos,hf,
   hc hg e (fun x _=>(he x).contact) hsum,fun x _=>he x,hv,
   (hg.mixed_eq _ _).le.trans ha'.cap⟩
 exact ha'.bill hh hp hε hτ hm hl₀ hb₀ hg ht hS hn hS' hD

end
section
theorem SmallGate.deep_bill{L₀:ℕ}(h:SmallGate a w b u r t 0 n m L₀ s f κ ε τ σ)
  (hh:Supply T y a w a P ρ₀)(hp:Prior D T y a w r t 0∨TypeCap D r t)
  (he:0<ε)(hτ:0≤τ)(hm:b≤ m)(hl₀:0<L₀)(hb₀:L₀≤b)
  (hg:DeepGauge B b u l s)
  (ht:CoupledTested B H b u l S y e f κ)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0):hh.Billed H D b u r t σ:=by
 subst n
 have h₀:0<strength B l b u:=hg.volume_eq.symm ▸ h.pos
 have h₁:=hh.coupled_part_bill hl₀ hb₀ h.size ht hp hS hD (h.deep_fit hg hτ he) hS' h₀
 have h₂:=h.valid S e hS' (fun x hx=>
  ⟨ht.positive x hx,(ht.orders x hx).upper.trans (le_trans (by
   have hd:=ht.model.degree
   rw[hg.first,one_weight] at hd
   exact hd.le) hm)⟩) ht.budget
 simp only[center,hg.volume_eq,hg.mixed_eq] at h₁
 exact⟨L₀,hl₀,hb₀,lt_of_le_of_lt (add_le_add le_rfl h₁) h₂⟩

theorem DeepLicensed.bill(h:DeepLicensed a w b u r t 0 n f σ)
  (hh:Supply T y a w a P ρ₀)(hp:Prior D T y a w r t 0∨TypeCap D r t)
  (hH:TypeCap H b u)(hi:3∈H.vars)(hd:pderiv 3 H≠0)
  (ha:Accessible (Ideal.span {H}))(hf:0<f)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0)
  (hX:∀x∈S,eval (y x) H=0)
  (hc:∀{B:Box Coord}{l:ℕ},DeepBand B H b u (sRate b u) (vRate u) l →
   ∀e:J→ℕ,(∀x∈S,H∈thick (y x) (e x))→0 < ∑x∈S,e x →
    B.Scene H S y e (f/(l:ℚ)^2) (117768/(l:ℚ))):hh.Billed H D b u r t σ:=by
 obtain⟨B,l,m,L₀,s,κ,ε,τ,hm,hl₀,hb₀,hε,hτ,hg,ha'⟩:=h
 choose e he using fun x=>Exact.of_ne (y x) hH.prime.ne_zero
 have hv (x) (hx:x∈S):0<e x:=(he x).vanishes.mp (hX x hx)
 have hsum:0 < ∑x∈S,e x:=sum_pos hv hS'
 have ht:CoupledTested B H b u l S y e f κ:=
  ⟨hH.model hg.toRoom,ha,hd,hg.speed.pos,hf,
   hc (hg.band hH hi) e (fun x _=>(he x).contact) hsum,fun x _=>he x,hv,
   (hg.mixed_eq _ _).le.trans ha'.cap⟩
 exact ha'.deep_bill hh hp hε hτ hm hl₀ hb₀ hg ht hS hn hS' hD

end
end
end Aster71.Layers
end
noncomputable section
namespace Aster71.Contact.Entry
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H:Form k}{b u m c:ℕ}{f:Family}{T:Finset K}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
open Aster71.Tests
open JointSeed.Ordinary
variable{D:Form k}{j i r t z n l:ℕ}
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
theorem Leading.dual_empty(a:Leading ρ f E F H c)
  (g:MidConcrete k f jets):ThinClear g (toE H) (hits f jets H) H.totalDegree (Raw.index H):=by
 intro B l σ hg P ht
 have hs:Speeds B l 296 123:=hg.speed
 have hsub:incident P (hits f jets H) jets⊆f.labels:=incident_sub.trans a.incidence.inside
 rcases ht.charge with ⟨h,he⟩|⟨h,_,⟨Q,hQ,hq,htan⟩,he⟩
 · have h₀:Trace B P (incident P (hits f jets H) jets) jets l 296 123 190000:=by
    refine⟨h.prime,h.dim_eq,h.speeds,h.inj,h.sites,fun h'=>h.excess ?_⟩
    exact cap_mono h' (fun _=>le_rfl)
     (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (by positivity))
      (coeff_nonneg h.dim_eq.le))
   exact Frob.Curve.curve_exit g.supply hsub h₀ hs Dp Dp he
 exact Frob.speed_exit g.supply hsub h Dp hs Dp Dp
  he hq htan Frob.Bands.residue_estimate




variable{σ σ₁ σ₂:ℚ}{D₀:MvPolynomial Coord E}

def DualCost(b u r t n:ℕ)(σ:ℚ):Prop:=
 DeepLicensed 144500 63000 b u r t 0 n (117768^2) σ ∨
  (occupancy 7619 3284 b u 0 0 0 7619:ℚ)< midShortSum ∧
   (DeepLicensed 144500 63000 b u r t 0 n 7729500000 σ ∨
    u≤102∧ThinLicensed 144500 63000 b u r t 0 n 6160000000 σ)

theorem Leading.dual(a:Leading ρ f E F H c)
  (g:MidConcrete k f jets)(fit:Fits f 132125)(hc:1035≤c)
  (hp:Prior D₀ f.labels jets 144500 63000 r t 0∨TypeCap D₀ r t)
  (hS:T⊆hits f jets H)(hD:∀x∈T,eval (jets x) D₀≠0)
  (hn:0<n)(h₁:n≤T.card)
  (hcst:DualCost H.totalDegree (Raw.index H) r t n σ):
  g.supply.Billed (toE H) D₀ H.totalDegree (Raw.index H) r t σ:=by
 have h:=a.incidence
 have hd:=active_partial ((h.degree.le.trans a.degree).trans_lt
  (by decide:292<2130706433)) a.active
 have ha:=a.strip_access g fit hc
 obtain⟨S,hS',hs⟩:=exists_subset_card_eq h₁
 have hS:=hS'.trans hS
 have hv:∀x∈S,eval (jets x) D₀≠0:=fun x hx=>hD x (hS' hx)
 have hh:∀x∈S,eval (jets x) (toE H)=0:=fun x hx=>h.vanishes x (hS hx)
 have hS₀:=card_pos.mp (hs.symm ▸ hn:0<S.card)
 rcases hcst with h₀|⟨cheap,bound⟩
 · refine h₀.bill g.supply hp h.toTypeCap a.active hd ha (by positivity)
    (hS.trans h.inside) hs hS₀ hv hh ?_
   intro B l hb e ho hw
   have hj:=g.jets_at (hS.trans h.inside)
   exact hb.mid_scene g.rates Dp hj ho hw (by positivity)
    (hb.mid_ordinary g.rates Dp hj)
 have hx:=g.supply'.auxiliary (Prior.none _ _ _ _ _) h.toTypeCap hd (h.coprime (by simp))
  Dp cheap
 rcases bound with h₀|⟨hu,h₀⟩
 · refine h₀.bill g.supply hp h.toTypeCap a.active hd ha (by positivity)
    (hS.trans h.inside) hs hS₀ hv hh ?_
   intro B l hb e ho hw
   have hj:=g.jets_at (hS.trans h.inside)
   obtain⟨V,hV,hdeg,hfw,hsf,hv⟩:=hx.subset (hS.trans h.inside)
   refine hb.mid_scene g.rates Dp hj ho hw (by positivity) ?_
   exact hb.broad_solid g.rates g.properties hj a.box le_rfl
    ⟨V,hV,hdeg.trans Dp,hsf,hv⟩
 refine h₀.bill g.supply hp h.toTypeCap a.active hd ha (by positivity)
  (hS.trans h.inside) hs hS₀ hv hh ?_
 intro B l s hg e ho hw
 obtain⟨V,hV,hdeg,hfw,hsf,hv⟩:=hx.subset h.inside
 have ht:ThinClear g (toE H) (hits f jets H) H.totalDegree (Raw.index H):=a.dual_empty g
 have hi:=a.active
 have hb:=a.degree
 have hR:=a.box
 have hj:=g.jets_at h.inside
 obtain⟨κ₀,hι⟩:=g.properties.inclusion
 have hspeed:Speeds B l 296 123:=hg.speed
 have hmodel:=h.toTypeCap.model hg.toRoom
 have hβ:=g.rates.bounds.2.2.2.2.2.2.2.2.2.1
 have hmax:=g.rates.bounds.2.2.1
 have hc:=g.rates.bounds.2.2.2.1
 have hl:=hg.scale
 refine⟨h.prime,hg.toStandard,ho,hw,?_,?_,by positivity,by positivity⟩
 · exact(hj.thin_surface hspeed hι g.properties.deriv g.properties.char g.rates
    (by omega) g.properties.upper g.rates.ceiling hg.scale hg.multiple
    (hspeed.vertical.trans hg.flat.le) hg.enlarged (ht hg) hmodel.law hi hb (by omega) h.prime hR le_rfl
    ⟨V,hV,hdeg.trans Dp,hfw,hsf,hv⟩).sub hS
 · exact(hj.thin_curve hspeed g.rates (by omega) (by omega) hg.enlarged (ht hg)).sub hS



end Aster71.Contact.Entry
end
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census
open scoped Classical Pointwise
section
variable{E J:Type} [Field E]
 {H D F:MvPolynomial (Fin 4) E}
 {B:Box (Fin 4)}{V:Submodule E (MvPolynomial (Fin 4) E)}
 {b u i j m n a w q r t:ℕ}
 {T S:Finset J}{y:J→Fin 4→E}{e:J→ℕ}
 {l:ℕ}{f ε κ:ℚ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
structure DoubleCap(D:MvPolynomial (Fin 4) E) (r t:ℕ):Prop where
 nonzero:D≠0
 degree:r≤D.totalDegree
 index:t≤ idx D
theorem envelope_cluster(hV:V≤flat.frame E a w)
  (hp:DoubleCap D r t)(h:TypeCap H b u)(j i:ℕ):
  Envelope (residual D H V j 0 i) a w ((j-0)*r+i*b) ((j-0)*t+i*u):=by
 have hd:=pow_ne_zero (j-0) hp.nonzero
 have hh:=pow_ne_zero i h.prime.ne_zero
 refine Envelope.of_extraction hV (mul_ne_zero hd hh) ?_ ?_
 · rw[totalDegree_mul_of_isDomain hd hh,pow_degree hp.nonzero,
    pow_degree h.prime.ne_zero,h.degree]
   exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hp.degree) _
 change _≤weightedTotalDegree Fin.val (D^(j-0)*H^i)
 rw[weight_mul _ hd hh,←idx,←idx,idx_pow hp.nonzero,idx_pow h.prime.ne_zero,
  h.index]
 exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hp.index) _

namespace Stage
variable(h:Stage T y a w j V)(hp:DoubleCap D r t)(hH:TypeCap H b u)
include h hp hH

theorem rank_first{L:ℕ}(hl:0<L)(hb:L≤b):
  finrank E (extract (D^j) V)≤roomAt a w b u r t 0 j +
   ∑i∈range (min j (depthBound a r 0 L)),partAt H D V j 0 i:=by
 let R:=depthBound a r 0 L
 have he (s:ℕ):(∑i∈range s,partAt H D V j 0 i) +
   finrank E (residual D H V j 0 s)=finrank E (extract (D^j) V):=by
  have hx:=extract_sum (extract_le (pow_ne_zero j hp.nonzero) h.cap)
   hH.prime.ne_zero (one_ne_zero:(1:MvPolynomial (Fin 4) E)≠0)
   (fun F _=>one_dvd F) s
  rw[show residual D H V j 0 s=extract (1*H^s) (extract (D^j) V) by
   rw[residual,Nat.sub_zero,extract_mul,one_mul]]
  simpa only[partAt,residual,Nat.sub_zero,one_mul,extract_mul] using hx
 by_cases hj:j≤R
 · rw[min_eq_left hj,←he j,add_comm]
   exact Nat.add_le_add_right (envelope_cluster h.cap hp hH j j).rank _
 have hs:a+0*r<R*(L+r):=by
  rw[show R=(a+0*r)/(L+r)+1 from rfl]
  exact(Nat.div_lt_iff_lt_mul (show 0<L+r by omega)).mp (by omega)
 have hj':R≤j:=by omega
 have h₁:=Nat.mul_le_mul_right r (show R≤j-0+0 by omega)
 rw[Nat.add_mul] at h₁
 rw[Nat.mul_add] at hs
 have h₂:=Nat.mul_le_mul_left R hb
 have hbad:¬ ((j-0)*r+R*b≤a∧(j-0)*t+R*u≤w):=by omega
 have hzero:=(envelope_cluster h.cap hp hH j R).rank
 rw[debit,if_neg hbad] at hzero
 rw[min_eq_right hj',←he R,add_comm]
 exact Nat.add_le_add_right (hzero.trans (Nat.zero_le _)) _

end Stage

namespace CoupledTested
variable(h:CoupledTested B H b u l S y e f κ)
include h

theorem residual_cluster[Infinite E](hm:CoupledMargin B b u l a w S.card f κ ε)
  (hp:DoubleCap D r t)(hV:Stage T y a w j V)
  (hS:S⊆T)(hd:∀x∈S,eval (y x) D≠0)(i:ℕ):
  6*720*(strength B l b u)^2*partAt H D V j 0 i ≤
   cube (charge B l b u (a+3) (w+3)+ε+(0:ℕ)*charge B l b u r t -
    i*charge B l b u b u-j*charge B l b u r t -
    (720/f)*((∑x∈S,(j-i*e x)*e x:ℕ):ℚ)):=by
 have hH:TypeCap H b u:=by
  have h₁:=h.model.degree
  have h₂:=h.model.index
  rw[h.model.room.first,one_weight] at h₁
  rw[h.model.room.second] at h₂
  exact⟨h.model.prime,h₁,h₂⟩
 have hh:=envelope_cluster hV.cap hp hH j i
 by_cases h₀:residual D H V j 0 i= ⊥
 · rw[partAt,h₀,Box.imageDim,Submodule.map_bot,finrank_bot,Nat.cast_zero,mul_zero]
   exact cube_pos _
 have h₁:=h.bound hm (Nat.sub_le ..) (Nat.sub_le ..) hh.frame
  (v:=fun x=>j-i*e x) (fun F hF x hx=>hV.residual_contact hS hd h.orders hF _ hx)
 refine h₁.trans (cube_mono (sub_le_sub ?_ le_rfl))
 obtain⟨ha,hw⟩:=hh.fit h₀
 linarith only[charge_balance h.model.room l ha hw]

end CoupledTested

namespace ThinTested
variable(h:ThinTested B H b u l S y e f κ)
include h

theorem residual_cluster[Infinite E](hm:ThinMargin B b u l a w S.card f κ ε)
  (hp:DoubleCap D r t)(hV:Stage T y a w j V)
  (hS:S⊆T)(hd:∀x∈S,eval (y x) D≠0)(i:ℕ):
  6*720*(strength B l b u)^2*partAt H D V j 0 i ≤
   cube (charge B l b u (a+3) (w+3)+ε+(0:ℕ)*charge B l b u r t -
    i*charge B l b u b u-j*charge B l b u r t -
    (720/f)*((∑x∈S,(j-i*e x)*e x:ℕ):ℚ)):=by
 have hH:TypeCap H b u:=by
  have h₁:=h.model.degree
  have h₂:=h.model.index
  rw[h.model.room.first,one_weight] at h₁
  rw[h.model.room.second] at h₂
  exact⟨h.model.prime,h₁,h₂⟩
 have hh:=envelope_cluster hV.cap hp hH j i
 by_cases h₀:residual D H V j 0 i= ⊥
 · rw[partAt,h₀,Box.imageDim,Submodule.map_bot,finrank_bot,Nat.cast_zero,mul_zero]
   exact cube_pos _
 have h₁:=h.bound hm (Nat.sub_le ..) (Nat.sub_le ..) hh.frame
  (v:=fun x=>j-i*e x) (fun F hF x hx=>hV.residual_contact hS hd h.orders hF _ hx)
 refine h₁.trans (cube_mono (sub_le_sub ?_ le_rfl))
 obtain⟨ha,hw⟩:=hh.fit h₀
 linarith only[charge_balance h.model.room l ha hw]

end ThinTested

private def clusterHeld(V:Submodule E (MvPolynomial (Fin 4) E))(F:MvPolynomial (Fin 4) E):=
 V⊓LinearMap.ker (Ideal.Quotient.mkₐ E (Ideal.span {F})).toLinearMap

private theorem clusterHeld_le(F:MvPolynomial (Fin 4) E):clusterHeld V F≤V:=inf_le_left

private theorem mem_clusterHeld{Q:MvPolynomial (Fin 4) E}:
  Q∈clusterHeld V F↔Q∈V∧F∣Q:=by
 rw[clusterHeld,Submodule.mem_inf,LinearMap.mem_ker]
 change Q∈V∧Ideal.Quotient.mk _ Q=0↔_
 rw[Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]

private theorem merge_image[FiniteDimensional E V](hc:IsRelPrime D H):
  Box.imageDim (Ideal.span {D*H}) V ≤
  Box.imageDim (Ideal.span {H}) V+Box.imageDim (Ideal.span {D}) V:=by
 have hr (F:MvPolynomial (Fin 4) E):
   Box.imageDim (Ideal.span {F}) V+finrank E (clusterHeld V F)=finrank E V:=
  filtered_rank (Ideal.Quotient.mkₐ E (Ideal.span {F})).toLinearMap V
 have hi:clusterHeld V D⊓clusterHeld V H=clusterHeld V (D*H):=by
  ext Q
  rw[Submodule.mem_inf,mem_clusterHeld,mem_clusterHeld,mem_clusterHeld]
  exact⟨fun h=>⟨h.1.1,hc.mul_dvd h.1.2 h.2.2⟩,fun h=>
   ⟨⟨h.1,(dvd_mul_right ..).trans h.2⟩,⟨h.1,(dvd_mul_left ..).trans h.2⟩⟩⟩
 have _:=Submodule.finiteDimensional_of_le (clusterHeld_le (V:=V) D)
 have _:=Submodule.finiteDimensional_of_le (clusterHeld_le (V:=V) H)
 have hu:=Submodule.finrank_mono (sup_le (clusterHeld_le (V:=V) D) (clusterHeld_le (V:=V) H))
 have hs:=Submodule.finrank_sup_add_finrank_inf_eq (clusterHeld V D) (clusterHeld V H)
 rw[hi] at hs
 have h₁:=hr D
 have h₂:=hr H
 have h₃:=hr (D*H)
 omega

private theorem image_sum{α:Type}(F:α→MvPolynomial (Fin 4) E){S:Finset α}
  [FiniteDimensional E V](hc:∀x∈S, ∀z∈S,x≠z→IsRelPrime (F x) (F z)):
  Box.imageDim (Ideal.span {(∏x∈S,F x)^j}) V ≤
   ∑x∈S,Box.imageDim (Ideal.span {(F x)^j}) V:=by
 classical
 induction S using Finset.induction_on with
 | empty=>
  rw[prod_empty,one_pow,sum_empty]
  have he:=extract_step (V:=V) (one_ne_zero:(1:MvPolynomial (Fin 4) E)≠0)
  rw[extract_one] at he
  omega
 | @insert x S hx ih=>
  have hco:IsRelPrime (F x) (∏z∈S,F z):=
   IsRelPrime.prod_right fun z hz=>
    hc x (mem_insert_self ..) z (mem_insert_of_mem hz) (fun he=>hx (he.symm ▸ hz))
  have hle:=ih (fun p hp q hq hne=>hc p (mem_insert_of_mem hp) q (mem_insert_of_mem hq) hne)
  rw[prod_insert hx,mul_pow,sum_insert hx,add_comm]
  exact(merge_image (V:=V) hco.pow).trans (Nat.add_le_add_right hle _)

private theorem Stage.image_trim(h:Stage T y a w j V)
  (hp:TypeCap D r t){M:ℕ}(h₃:0<M)(h₄:M≤r):
  Box.imageDim (Ideal.span {D^j}) V ≤
   ∑i∈range (min j (depthBound a 0 0 M)),partAt D 1 V j 0 i:=by
 have _:=Submodule.finiteDimensional_of_le h.cap
 have hdim:=extract_step (V:=V) (pow_ne_zero j hp.prime.ne_zero)
 let R:=depthBound a 0 0 M
 by_cases hj:j≤R
 · have he:(∑i∈range j,partAt D 1 V j 0 i) +
     finrank E (extract (D^j) V)=finrank E V:=by
    rw[show extract (D^j) V=extract (1*D^j) V by rw[one_mul]]
    simpa only[partAt,residual,one_pow,one_mul] using
     extract_sum h.cap hp.prime.ne_zero
      (one_ne_zero:(1:MvPolynomial (Fin 4) E)≠0) (fun F _=>one_dvd F) j
   rw[min_eq_left hj]
   exact(Nat.add_right_cancel (hdim.trans he.symm)).le
 have hs:a<R*M:=by
  rw[show R=a/M+1 by simp[R,depthBound]]
  exact(Nat.div_lt_iff_lt_mul h₃).mp (by omega)
 have hbad:¬ ((j-0)*0+j*r≤a∧(j-0)*0+j*t≤w):=by
  have hh:=Nat.mul_le_mul (show R≤j by omega) h₄
  omega
 have hx:=h.rank_trim (Prior.none T y a w 0) hp h₃ h₄
 rw[roomAt,debit,if_neg hbad,zero_add] at hx
 exact((Nat.le_add_right ..).trans_eq hdim).trans hx

section Cluster
open Aster71.Contact
variable{k:Type} [Field k][Algebra (Polynomial k) E]
local notation "toE" => MvPolynomial.map (σ:=Fin 4) (algebraMap (Polynomial k) E)

theorem Stage.rank_cluster{S:Finset (Form k)}{l:Form k→ℕ}{L:ℕ}
  (h:Stage T y a w j V)(hp:DoubleCap D r t)(hH:TypeCap H b u)
  (hl:0<L)(hb:L≤b)(he:D= ∏G∈S,toE G)
  (hc:∀G∈S,TypeCap (toE G) G.totalDegree (Raw.index G))
  (hco:∀G∈S,∀F∈S,G≠F→IsRelPrime (toE G) (toE F))
  (h₁:∀G∈S,0<l G)(h₂:∀G∈S,l G≤G.totalDegree):
  finrank E V≤roomAt a w b u r t 0 j +
   (∑i∈range (min j (depthBound a r 0 L)),partAt H D V j 0 i) +
   ∑G∈S, ∑i∈range (min j (depthBound a 0 0 (l G))),partAt (toE G) 1 V j 0 i:=by
 have _:=Submodule.finiteDimensional_of_le h.cap
 have hz:=extract_step (V:=V) (pow_ne_zero j hp.nonzero)
 rw[←hz,add_comm]
 refine Nat.add_le_add (h.rank_first hp hH hl hb) ?_
 rw[he]
 exact(image_sum (V:=V) (j:=j) (S:=S) (fun G=>toE G) hco).trans
  (sum_le_sum fun G hG=>h.image_trim (hc _ hG) (h₁ _ hG) (h₂ _ hG))

end Cluster


end
section
local notation "Coord" => Fin 4
variable{E J:Type} [Field E]
 {H F G D:MvPolynomial Coord E}{x:Coord→E}
 {B:Box Coord}{V:Submodule E (MvPolynomial Coord E)}
 {b u i j m n a w q r t z:ℕ}
 {T S:Finset J}{y:J→ Coord→E}{e:J→ℕ}
 {A C:ℚ}
section
variable{P:ℕ→MvPolynomial Coord E→ Prop}{N l:ℕ}{f κ ε σ σ₁ σ₂:ℚ}
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
namespace Supply
variable(h:Supply T y a w N P σ)
include h
theorem thin_cluster_sum[Infinite E]{L:ℕ}(hl:0<L)(hb:L≤b)
  (hd:ThinTested B H b u l S y e f κ)
  (hp:Prior D T y a w r t 0∨DoubleCap D r t)(hS:S⊆T)(hD:∀x∈S,eval (y x) D≠0)
  (hm:ThinMargin B b u l a w S.card f κ ε)
  (hS₀:S.Nonempty)(hh:0<strength B l b u)(hj:j<N):
  (↑(∑i∈range (min (j+1) (depthBound a r 0 L)),
   partAt H D (h.spaces j) (j+1) 0 i):ℚ) ≤
   ∑i∈range (min (j+1) (depthBound a r 0 L)),
    meanCell (strength B l b u) (charge B l b u b u) (charge B l b u r t)
     (center B l b u a w r t 0 ε) (density f S.card) S e i (j+1):=by
 rw[Nat.cast_sum]
 refine sum_le_sum fun i _=> ?_
 have hs:(0:ℚ)<S.card:=Nat.cast_pos.mpr (card_pos.mpr hS₀)
 have hdens:density f S.card*meanDebt S e i (j+1) =
   (720/f)*((∑x∈S,((j+1)-i*e x)*e x:ℕ):ℚ):=by
  unfold density meanDebt debt
  rw[←Nat.cast_sum]
  field_simp
 unfold meanCell scaled center
 rw[hdens,le_div_iff₀ (by positivity),mul_comm]
 rcases hp with hp|hp
 · exact hd.residual_bound hm hp (h.proper j hj) hS hD i
 · exact hd.residual_cluster hm hp (h.proper j hj) hS hD i

theorem thin_cluster_bill[Infinite E]{L:ℕ}(hl:0<L)(hb:L≤b)(hn:N≤144500)
  (hd:ThinTested B H b u l S y e f κ)
  (hp:Prior D T y a w r t 0∨DoubleCap D r t)(hS:S⊆T)(hD:∀x∈S,eval (y x) D≠0)
  (hm:ThinMargin B b u l a w S.card f κ ε)
  (hS₀:S.Nonempty)(hh:0<strength B l b u):
  (h.matched H D r L:ℚ) ≤
   meanBill (strength B l b u) (charge B l b u b u) (charge B l b u r t)
    (center B l b u a w r t 0 ε) (density f S.card) (depthBound a r 0 L) S e:=by
 have h₀:=sum_le_sum (s:=range N) fun j hj=>
  h.thin_cluster_sum hl hb hd hp hS hD hm hS₀ hh (mem_range.mp hj)
 rw[←Nat.cast_sum] at h₀
 have h₁:=triangle_trim
  (meanCell (strength B l b u) (charge B l b u b u) (charge B l b u r t)
   (center B l b u a w r t 0 ε) (density f S.card) S e)
  (fun i j=>scaled_pos ..) N (depthBound a r 0 L) hn
 exact h₀.trans h₁

theorem coupled_cluster_sum[Infinite E]{L:ℕ}(hl:0<L)(hb:L≤b)
  (hd:CoupledTested B H b u l S y e f κ)
  (hp:Prior D T y a w r t 0∨DoubleCap D r t)(hS:S⊆T)(hD:∀x∈S,eval (y x) D≠0)
  (hm:CoupledMargin B b u l a w S.card f κ ε)
  (hS₀:S.Nonempty)(hh:0<strength B l b u)(hj:j<N):
  (↑(∑i∈range (min (j+1) (depthBound a r 0 L)),
   partAt H D (h.spaces j) (j+1) 0 i):ℚ) ≤
   ∑i∈range (min (j+1) (depthBound a r 0 L)),
    meanCell (strength B l b u) (charge B l b u b u) (charge B l b u r t)
     (center B l b u a w r t 0 ε) (density f S.card) S e i (j+1):=by
 rw[Nat.cast_sum]
 refine sum_le_sum fun i _=> ?_
 have hs:(0:ℚ)<S.card:=Nat.cast_pos.mpr (card_pos.mpr hS₀)
 have hdens:density f S.card*meanDebt S e i (j+1) =
   (720/f)*((∑x∈S,((j+1)-i*e x)*e x:ℕ):ℚ):=by
  unfold density meanDebt debt
  rw[←Nat.cast_sum]
  field_simp
 unfold meanCell scaled center
 rw[hdens,le_div_iff₀ (by positivity),mul_comm]
 rcases hp with hp|hp
 · exact hd.residual_bound hm hp (h.proper j hj) hS hD i
 · exact hd.residual_cluster hm hp (h.proper j hj) hS hD i

theorem coupled_cluster_bill[Infinite E]{L:ℕ}(hl:0<L)(hb:L≤b)(hn:N≤144500)
  (hd:CoupledTested B H b u l S y e f κ)
  (hp:Prior D T y a w r t 0∨DoubleCap D r t)(hS:S⊆T)(hD:∀x∈S,eval (y x) D≠0)
  (hm:CoupledMargin B b u l a w S.card f κ ε)
  (hS₀:S.Nonempty)(hh:0<strength B l b u):
  (h.matched H D r L:ℚ) ≤
   meanBill (strength B l b u) (charge B l b u b u) (charge B l b u r t)
    (center B l b u a w r t 0 ε) (density f S.card) (depthBound a r 0 L) S e:=by
 have h₀:=sum_le_sum (s:=range N) fun j hj=>
  h.coupled_cluster_sum hl hb hd hp hS hD hm hS₀ hh (mem_range.mp hj)
 rw[←Nat.cast_sum] at h₀
 have h₁:=triangle_trim
  (meanCell (strength B l b u) (charge B l b u b u) (charge B l b u r t)
   (center B l b u a w r t 0 ε) (density f S.card) S e)
  (fun i j=>scaled_pos ..) N (depthBound a r 0 L) hn
 exact h₀.trans h₁

end Supply
end
section
variable{s κ ε τ f σ ρ₀:ℚ}{l:ℕ}{P:ℕ→MvPolynomial Coord E→ Prop}
 [Infinite E]
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
section
theorem ThinGate.cluster_bill{L₀:ℕ}(h:ThinGate a w b u r t 0 n m L₀ s f κ ε τ σ)
  (hh:Supply T y a w a P ρ₀)(hp:Prior D T y a w r t 0∨DoubleCap D r t)
  (he:0<ε)(hτ:0≤τ)(hm:b≤ m)(hl₀:0<L₀)(hb₀:L₀≤b)
  (hg:ThinGauge B b u l s)
  (ht:ThinTested B H b u l S y e f κ)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0):hh.Billed H D b u r t σ:=by
 subst n
 have h₀:0<strength B l b u:=hg.volume_eq.symm ▸ h.pos
 have h₁:=hh.thin_cluster_bill hl₀ hb₀ h.size ht hp hS hD (h.fit hg hτ he) hS' h₀
 have h₂:=h.valid S e hS' (fun x hx=>
  ⟨ht.positive x hx,(ht.orders x hx).upper.trans (le_trans (by
   have hd:=ht.model.degree
   rw[hg.first,one_weight] at hd
   exact hd.le) hm)⟩) ht.budget
 simp only[center,hg.volume_eq,hg.mixed_eq] at h₁
 exact⟨L₀,hl₀,hb₀,lt_of_le_of_lt (add_le_add le_rfl h₁) h₂⟩

theorem ThinLicensed.cluster_bill(h:ThinLicensed a w b u r t 0 n f σ)
  (hh:Supply T y a w a P ρ₀)(hp:Prior D T y a w r t 0∨DoubleCap D r t)
  (hH:TypeCap H b u)(hi:3∈H.vars)(hd:pderiv 3 H≠0)
  (ha:Accessible (Ideal.span {H}))(hf:0<f)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0)
  (hX:∀x∈S,eval (y x) H=0)
  (hc:∀{B:Box Coord}{l:ℕ}{s:ℚ},ThinGauge B b u l s →
   ∀e:J→ℕ,(∀x∈S,H∈thick (y x) (e x))→0 < ∑x∈S,e x →
    B.Scene H S y e (f/(l:ℚ)^2) (194000/(l:ℚ))):hh.Billed H D b u r t σ:=by
 obtain⟨B,l,m,L₀,s,κ,ε,τ,hm,hl₀,hb₀,hε,hτ,hg,ha'⟩:=h
 choose e he using fun x=>Exact.of_ne (y x) hH.prime.ne_zero
 have hv (x) (hx:x∈S):0<e x:=(he x).vanishes.mp (hX x hx)
 have hsum:0 < ∑x∈S,e x:=sum_pos hv hS'
 have ht:ThinTested B H b u l S y e f κ:=
  ⟨hH.model hg.toRoom,ha,hd,hg.speed.pos,hf,
   hc hg e (fun x _=>(he x).contact) hsum,fun x _=>he x,hv,
   (hg.mixed_eq _ _).le.trans ha'.cap⟩
 exact ha'.cluster_bill hh hp hε hτ hm hl₀ hb₀ hg ht hS hn hS' hD

end
section
theorem SmallGate.deep_cluster{L₀:ℕ}(h:SmallGate a w b u r t 0 n m L₀ s f κ ε τ σ)
  (hh:Supply T y a w a P ρ₀)(hp:Prior D T y a w r t 0∨DoubleCap D r t)
  (he:0<ε)(hτ:0≤τ)(hm:b≤ m)(hl₀:0<L₀)(hb₀:L₀≤b)
  (hg:DeepGauge B b u l s)
  (ht:CoupledTested B H b u l S y e f κ)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0):hh.Billed H D b u r t σ:=by
 subst n
 have h₀:0<strength B l b u:=hg.volume_eq.symm ▸ h.pos
 have h₁:=hh.coupled_cluster_bill hl₀ hb₀ h.size ht hp hS hD (h.deep_fit hg hτ he) hS' h₀
 have h₂:=h.valid S e hS' (fun x hx=>
  ⟨ht.positive x hx,(ht.orders x hx).upper.trans (le_trans (by
   have hd:=ht.model.degree
   rw[hg.first,one_weight] at hd
   exact hd.le) hm)⟩) ht.budget
 simp only[center,hg.volume_eq,hg.mixed_eq] at h₁
 exact⟨L₀,hl₀,hb₀,lt_of_le_of_lt (add_le_add le_rfl h₁) h₂⟩

theorem DeepLicensed.cluster_bill(h:DeepLicensed a w b u r t 0 n f σ)
  (hh:Supply T y a w a P ρ₀)(hp:Prior D T y a w r t 0∨DoubleCap D r t)
  (hH:TypeCap H b u)(hi:3∈H.vars)(hd:pderiv 3 H≠0)
  (ha:Accessible (Ideal.span {H}))(hf:0<f)
  (hS:S⊆T)(hn:S.card=n)(hS':S.Nonempty)
  (hD:∀x∈S,eval (y x) D≠0)
  (hX:∀x∈S,eval (y x) H=0)
  (hc:∀{B:Box Coord}{l:ℕ},DeepBand B H b u (sRate b u) (vRate u) l →
   ∀e:J→ℕ,(∀x∈S,H∈thick (y x) (e x))→0 < ∑x∈S,e x →
    B.Scene H S y e (f/(l:ℚ)^2) (117768/(l:ℚ))):hh.Billed H D b u r t σ:=by
 obtain⟨B,l,m,L₀,s,κ,ε,τ,hm,hl₀,hb₀,hε,hτ,hg,ha'⟩:=h
 choose e he using fun x=>Exact.of_ne (y x) hH.prime.ne_zero
 have hv (x) (hx:x∈S):0<e x:=(he x).vanishes.mp (hX x hx)
 have hsum:0 < ∑x∈S,e x:=sum_pos hv hS'
 have ht:CoupledTested B H b u l S y e f κ:=
  ⟨hH.model hg.toRoom,ha,hd,hg.speed.pos,hf,
   hc (hg.band hH hi) e (fun x _=>(he x).contact) hsum,fun x _=>he x,hv,
   (hg.mixed_eq _ _).le.trans ha'.cap⟩
 exact ha'.deep_cluster hh hp hε hτ hm hl₀ hb₀ hg ht hS hn hS' hD

end
end
end
end Aster71.Layers
end
noncomputable section
namespace Aster71.Contact.Entry
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H:Form k}{b u m c:ℕ}{f:Family}{T:Finset K}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
open Aster71.Tests
open JointSeed.Ordinary
variable{D:Form k}{j i r t z n l:ℕ}
variable{σ σ₁ σ₂:ℚ}{D₀:MvPolynomial Coord E}
set_option maxHeartbeats 4000000
set_option maxRecDepth 50000
theorem Leading.group_bill(a:Leading ρ f E F H c)
  (g:MidConcrete k f jets)(fit:Fits f 132125)(hc:1035≤c)
  (hp:Prior D₀ f.labels jets 144500 63000 r t 0∨DoubleCap D₀ r t)
  (hS:T⊆hits f jets H)(hD:∀x∈T,eval (jets x) D₀≠0)
  (hn:0<n)(h₁:n≤T.card)
  (hcst:DualCost H.totalDegree (Raw.index H) r t n σ):
  g.supply.Billed (toE H) D₀ H.totalDegree (Raw.index H) r t σ:=by
 have h:=a.incidence
 have hd:=active_partial ((h.degree.le.trans a.degree).trans_lt
  (by decide:292<2130706433)) a.active
 have ha:=a.strip_access g fit hc
 obtain⟨S,hS',hs⟩:=exists_subset_card_eq h₁
 have hS:=hS'.trans hS
 have hv:∀x∈S,eval (jets x) D₀≠0:=fun x hx=>hD x (hS' hx)
 have hh:∀x∈S,eval (jets x) (toE H)=0:=fun x hx=>h.vanishes x (hS hx)
 have hS₀:=card_pos.mp (hs.symm ▸ hn:0<S.card)
 rcases hcst with h₀|⟨cheap,bound⟩
 · refine h₀.cluster_bill g.supply hp h.toTypeCap a.active hd ha (by positivity)
    (hS.trans h.inside) hs hS₀ hv hh ?_
   intro B l hb e ho hw
   have hj:=g.jets_at (hS.trans h.inside)
   exact hb.mid_scene g.rates Dp hj ho hw (by positivity)
    (hb.mid_ordinary g.rates Dp hj)
 have hx:=g.supply'.auxiliary (Prior.none _ _ _ _ _) h.toTypeCap hd (h.coprime (by simp))
  Dp cheap
 rcases bound with h₀|⟨hu,h₀⟩
 · refine h₀.cluster_bill g.supply hp h.toTypeCap a.active hd ha (by positivity)
    (hS.trans h.inside) hs hS₀ hv hh ?_
   intro B l hb e ho hw
   have hj:=g.jets_at (hS.trans h.inside)
   obtain⟨V,hV,hdeg,hfw,hsf,hv⟩:=hx.subset (hS.trans h.inside)
   refine hb.mid_scene g.rates Dp hj ho hw (by positivity) ?_
   exact hb.broad_solid g.rates g.properties hj a.box le_rfl
    ⟨V,hV,hdeg.trans Dp,hsf,hv⟩
 refine h₀.cluster_bill g.supply hp h.toTypeCap a.active hd ha (by positivity)
  (hS.trans h.inside) hs hS₀ hv hh ?_
 intro B l s hg e ho hw
 obtain⟨V,hV,hdeg,hfw,hsf,hv⟩:=hx.subset h.inside
 have ht:ThinClear g (toE H) (hits f jets H) H.totalDegree (Raw.index H):=a.dual_empty g
 have hi:=a.active
 have hb:=a.degree
 have hR:=a.box
 have hj:=g.jets_at h.inside
 obtain⟨κ₀,hι⟩:=g.properties.inclusion
 have hspeed:Speeds B l 296 123:=hg.speed
 have hmodel:=h.toTypeCap.model hg.toRoom
 have hβ:=g.rates.bounds.2.2.2.2.2.2.2.2.2.1
 have hmax:=g.rates.bounds.2.2.1
 have hc:=g.rates.bounds.2.2.2.1
 have hl:=hg.scale
 refine⟨h.prime,hg.toStandard,ho,hw,?_,?_,by positivity,by positivity⟩
 · exact(hj.thin_surface hspeed hι g.properties.deriv g.properties.char g.rates
    (by omega) g.properties.upper g.rates.ceiling hg.scale hg.multiple
    (hspeed.vertical.trans hg.flat.le) hg.enlarged (ht hg) hmodel.law hi hb (by omega) h.prime hR le_rfl
    ⟨V,hV,hdeg.trans Dp,hfw,hsf,hv⟩).sub hS
 · exact(hj.thin_curve hspeed g.rates (by omega) (by omega) hg.enlarged (ht hg)).sub hS



def cleanHits(f:Family)(y:K→ Coord→E)(H:Form k)(S:Finset (Form k)):=
 hits f y H \ S.biUnion (fun G=>hits f y G \ sites f y H G)

theorem cleanHits_lower(S:Finset (Form k)):
  (hits f jets H).card≤(cleanHits f jets H S).card +
  ∑G∈S,((hits f jets G).card-(sites f jets H G).card):=by
 let U:=fun G:Form k=>hits f jets G \ sites f jets H G
 have hu:=card_biUnion_le (s:=S) (t:=U)
 have hw:∀G,(U G).card=(hits f jets G).card-(sites f jets H G).card:=
  fun G=>card_sdiff_of_subset (sites_subset ..)
 simp only[hw] at hu
 calc
  _≤(cleanHits f jets H S ∪ S.biUnion U).card:=card_le_card (by
   intro z hz
   by_cases h:z∈S.biUnion U
   · exact mem_union_right _ h
   exact mem_union_left _ (mem_sdiff.mpr ⟨hz,h⟩))
  _≤_:=(card_union_le _ _).trans (Nat.add_le_add_left hu _)

theorem cleanHits_no(S:Finset (Form k)):
  ∀z∈cleanHits f jets H S,eval (jets z) (∏G∈S,toE G)≠0:=by
 intro z hz
 obtain⟨hin,hout⟩:=mem_sdiff.mp hz
 rw[map_prod]
 refine prod_ne_zero_iff.mpr ?_
 intro G hG hzero
 apply hout
 refine mem_biUnion.mpr ⟨G,hG,mem_sdiff.mpr ⟨?_,?_⟩⟩
 · exact mem_filter.mpr ⟨(mem_filter.mp hin).1,hzero⟩
 · intro hg
   exact(site_mem.mp hg).1.2 (mem_filter.mp hin).2


theorem Leading.group_deny(a:Leading ρ f E F H 2069)
  (g:MidConcrete k f jets)(fit:Fits f 132125)(S:Finset (Form k))
  (hs:∀G∈S,Leading ρ f E F G 1350)
  (hc:∀G∈S, ∀G'∈S,G≠G'→IsRelPrime (toE G) (toE G'))
  (hd:DoubleCap (∏G∈S,toE G) r t)
  (hn:0<n)(h₁:n≤(cleanHits f jets H S).card)
  (hsum:ℚ)(h₂:∀G∈S, ∃m:ℕ,0< m∧m≤(hits f jets G).card ∧
   DualCost G.totalDegree (Raw.index G) 0 0 m
    (occupancy 144500 63000 G.totalDegree (Raw.index G) 0 0 0 144500 +
     ((G.totalDegree+2*Raw.index G:ℕ):ℚ)*hsum))
  (hcst:DualCost H.totalDegree (Raw.index H) r t n σ₁)
  (hal:σ₁+(↑(∑G∈S,(G.totalDegree+2*Raw.index G)):ℚ)*hsum≤ midLongSum):
  False:=by
 let h:=g.supply
 let prod₀:= ∏G∈S,toE G
 have hy:=a.group_bill g fit Dp (Or.inr hd)
  (show cleanHits f jets H S⊆hits f jets H from sdiff_subset)
  (cleanHits_no _) hn h₁ hcst
 obtain⟨L,hL,hl,hy⟩:=hy
 have hx:∀G∈S, ∃M:ℕ,0<M∧M≤G.totalDegree ∧
   (h.matched (toE G) 1 0 M:ℚ)≤((G.totalDegree+2*Raw.index G:ℕ):ℚ)*hsum:=by
  intro G hG
  obtain⟨m,hm,hmg,hcg⟩:=h₂ G hG
  obtain⟨M,hM,hm',hx⟩:=(hs G hG).dual g fit Dp
   (Or.inl (Prior.none _ _ _ _ _)) (Subset.refl _) (by simp) hm hmg hcg
  exact⟨M,hM,hm',(lt_of_add_lt_add_left hx).le⟩
 choose! M hM hm hx using hx
 have hleft:(↑(∑G∈S,h.matched (toE G) 1 0 (M G)):ℚ) ≤
   (↑(∑G∈S,(G.totalDegree+2*Raw.index G)):ℚ)*hsum:=by
  rw[Nat.cast_sum,Nat.cast_sum,sum_mul]
  exact sum_le_sum hx
 have hb:∀G∈S,TypeCap (toE G) G.totalDegree (Raw.index G):=
  fun G hG=>(hs G hG).incidence.toTypeCap
 have ha:(∑j∈range 144500,finrank E (h.spaces j)) ≤
   occupancy 144500 63000 H.totalDegree (Raw.index H) r t 0 144500 +
   h.matched (toE H) prod₀ r L + ∑G∈S,h.matched (toE G) 1 0 (M G):=by
  unfold occupancy Supply.matched
  rw[sum_comm (s:=S),←sum_add_distrib,←sum_add_distrib]
  exact sum_le_sum fun j hj=>(h.proper j (mem_range.mp hj)).rank_cluster
   hd a.incidence.toTypeCap hL hl rfl hb hc hM hm
 have hh':=h.lower.trans (Nat.cast_le (α:=ℚ) |>.mpr ha)
 rw[Nat.cast_add,Nat.cast_add] at hh'
 have hfin:=lt_of_le_of_lt hh' (add_lt_add_of_lt_of_le hy hleft)
 exact hfin.not_ge hal

end Aster71.Contact.Entry
end
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000

noncomputable section
namespace Aster71.Contact.Entry
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Raw Layers JointSeed.Ordinary
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {k:Type} [Field k][CharP k 2130706433][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E]{ρ:K →+* k}
 {F H D:Form k}{f:Family}{c c' r t n m:ℕ}{σ₁ σ₂:ℚ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
theorem Leading.dual_cut(a:Leading ρ f E F D c)(b:Leading ρ f E F H c')
  (g:MidConcrete k f jets)(fit:Fits f 132125)(hc:1035≤c)(hc':1035≤c')
  (hr:r≤D.totalDegree)(ht:t≤Raw.index D)
  (hn:0<n)(hm:0< m)
  (h₁:n≤(hits f jets D).card)(h₂:m≤(sites f jets D H).card)
  (hc₁:DualCost D.totalDegree (Raw.index D) 0 0 n σ₁)
  (hc₂:DualCost H.totalDegree (Raw.index H) r t m σ₂)
  (hal:σ₁+σ₂≤ midLongSum+occupancy 144500 63000 D.totalDegree (Raw.index D) 0 0 0 144500):
  False:=by
 let h:=g.supply
 have hd':=a.incidence.toTypeCap
 have hd:DoubleCap (toE D) r t:=⟨hd'.prime.ne_zero,hd'.degree.symm ▸ hr,hd'.index.symm ▸ ht⟩
 obtain⟨M,hM,hMb,hx⟩:=a.dual g fit hc (Or.inl (Prior.none _ _ _ _ _))
  (Subset.refl _) (by simp) hn h₁ hc₁
 obtain⟨L,hL,hLb,hy⟩:=b.group_bill g fit hc' (Or.inr hd) (sites_subset f jets D H)
  (fun _ hx'=>(site_mem.mp hx').1.2) hm h₂ hc₂
 let S:Finset (Form k):={D}
 have hprod:toE D= ∏G∈S,toE G:=by simp only[S,prod_singleton]
 have htype:∀G∈S,TypeCap (toE G) G.totalDegree (Raw.index G):=by
  intro G hG
  rw[Finset.mem_singleton.mp hG]
  exact hd'
 have hcopr:∀G∈S,∀Q∈S,G≠Q→IsRelPrime (toE G) (toE Q):=by
  intro G hG Q hQ hne
  exact False.elim (hne ((Finset.mem_singleton.mp hG).trans (Finset.mem_singleton.mp hQ).symm))
 have hindex:∀G∈S,M≤G.totalDegree:=by
  intro G hG
  rw[Finset.mem_singleton.mp hG]
  exact hMb
 have ha:(∑j∈range 144500,finrank E (h.spaces j)) ≤
   occupancy 144500 63000 H.totalDegree (Raw.index H) r t 0 144500 +
   h.matched (toE H) (toE D) r L+h.matched (toE D) 1 0 M:=by
  unfold occupancy Supply.matched
  rw[←sum_add_distrib,←sum_add_distrib]
  refine sum_le_sum fun j hj=> ?_
  have hj':=(h.proper j (mem_range.mp hj)).rank_cluster (l:=fun _=>M)
   hd b.incidence.toTypeCap hL hLb hprod htype hcopr (fun _ _=>hM) hindex
  simpa only[S,sum_singleton] using hj'
 have hbound:=h.lower.trans (Nat.cast_le (α:=ℚ) |>.mpr ha)
 rw[Nat.cast_add,Nat.cast_add] at hbound
 linarith only[hx,hy,hbound,hal]

end Aster71.Contact.Entry
end
