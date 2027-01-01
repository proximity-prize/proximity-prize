import ProximityPrize.SubmissionLower.FluxGuard18
import ProximityPrize.SubmissionLower.FluxRuns18
import ProximityPrize.SubmissionLower.FluxYSolo18
import ProximityPrize.SubmissionLower.LineResult18
import ProximityPrize.SubmissionLower.YJoint18
import ProximityPrize.SubmissionLower.YFast18
set_option linter.all false

set_option Elab.async false

set_option autoImplicit false
section
/-! Combining linear and double interpolation with a screened quadratic chart. -/
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Lane18
variable{I₀:Finset K}{row:Lane18}{loss:ℕ}{o:Tiers}
open Deck
namespace Flux18
variable{δ₀:Derivation ℤ Φ Φ}
 {P:MvPolynomial Coord E}{J₀:K→ Coord→E}
open Plane
def Large:Prop:=
 ∀{E Φ:Type} [Field E] [Field Φ] [Algebra E Φ] [Infinite E]
  [CharP E 2130706433][CharP Φ 2130706433]
  {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:MvPolynomial Coord E}
  {d₀:Derivation ℤ E E}{δ₀:Derivation ℤ Φ Φ},
  principal φ H→Fractions φ.toRingHom→φ (pderiv 3 H)≠0 →
  Follows φ H d₀ δ₀→H.totalDegree≤39 →
  H.degreeOf 3=2→8<width H→ Angular18.Stronger φ δ₀ H.totalDegree (idx H) 12
structure Plans(b u n j:ℕ):Prop where
 short:Angular18.Screened b u n j (min u 8) 4 6 (2*b-4) (2*u-10)
 high:8<u→ Angular18.Screened b u n j (min u 12) (max 4 ((min u 12+1)/2)) 12 (2*b-4) (2*u-10)
/-- Both screened branches only use the double schedule to rule out
the bounded guard. This does not require an a priori full multiplicity bound. -/
theorem regular
  (τ:JetTrace18 ρ fam D S)
  (hh:Raw.Rich fam jets R H n)(g:MidConcrete k fam jets)
  (hH:PolyBox k 1100000000 (toE H))
  (hl:Reach18.High H.totalDegree (Raw.index H) n j)
  (hφ:principal φ (toE H))(hf:Fractions φ.toRingHom)
  (hs:YClip18.Strong H.totalDegree (Raw.index H) (YClip18.excess H) n j)
  (hd:Follows φ (toE H) g.d δ₀)
  (hdg:(toE H).degreeOf 3=2)(hm:¬ Multiplicity φ δ₀ 2)
  (hbl:8≤H.totalDegree)(hbh:H.totalDegree≤39)(hu:7≤Raw.index H)
  (hbig:8<Raw.index H→ Large)
  (hplan:Plans H.totalDegree (Raw.index H) n j):False:=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hn:φ (pderiv 3 (toE H))≠0:=fun h=>
  partial_out hh.full.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h))
 have hwide:=width_of_not_multiplicity hφ hn hd hm
 have hlead:∀ν∈(toE H).support,ν 3=2→ν 2=0:=
  fun ν hν he=>leading_of_not_multiplicity hφ hn hd hm ν hν (he.trans hdg.symm)
 have hcap:=(width_bound _).trans hh.full.index.le
 have hsafe:=YClip18.safe_impossible τ hh g hH hl hφ hf hs hd hdg
 by_cases hsmall:width (toE H)≤8
 · have hfit:Angular18.Fits φ (toE H) δ₀ (min (Raw.index H) 8) 4 6:=
    Angular18.Fits.short hdg (le_min hcap hsmall)
     ((Angle18.width_range hdg hlead).2.trans (by omega))
   exact finish τ hh g hH hl hφ hf hd hdg hbl hbh hu hfit hsafe hplan.short
 have hu':8<Raw.index H:=by omega
 have hfit:Angular18.Fits φ (toE H) δ₀ (min (Raw.index H) 12)
   (max 4 ((min (Raw.index H) 12+1)/2)) 12:=
  Angular18.Fits.regular hdg (le_min hcap (by omega)) hlead
   (fun _=>hbig hu' hφ hf hn hd (hh.full.degree.le.trans hbh) hdg (by omega))
 exact finish τ hh g hH hl hφ hf hd hdg hbl hbh hu hfit hsafe (hplan.high hu')
def Lines(b u γ n j:ℕ):Prop:=YClip18.Linear b u γ n j 6 1∨Direct18.Plans b u n j
theorem bound
  (hl:Reach18.High b u (unit18*q) j)
  (hs:∀γ≤u,YClip18.Strong b u γ (unit18*q) j)
  (h₀:∀γ≤u,Lines b u γ (unit18*q) j)
  (hbl:8≤b)(hbh:b≤39)(hu:7≤u)(hu':u≤17)(hbig:8<u→ Large)
  (hplan:Plans b u (unit18*q) j):Bound18 b u q:=by
 intro k E _ _ _ _ _ _ _ _ ρ fam F H g p r hb hi
 subst b u
 obtain⟨_,_,_,_,_,c,h₁,h₂⟩:=p.chord
 obtain⟨_,_,hτ⟩:=nau9 ρ c h₁ h₂
 obtain⟨L,hL,hEL,φ,hφ,hf⟩:=field (E:=E) r.full.prime
 have hx:=p.widebox r.toAtom
 obtain⟨δ₀,hd⟩:=has_shift hφ hf g.d
 have hstrong:=hs _ (YClip18.excess_le H)
 obtain⟨hdg,hm⟩:=YClip18.rigid hτ r g c.fixed hx hl hu' hφ hf hstrong
 have hdeg:(MvPolynomial.map (σ:=Fin 4) (algebraMap (Polynomial k) E) H).degreeOf 3=2:=by
  rcases h₀ _ (YClip18.excess_le H) with hlin|hdir
  · exact(YClip18.joint hτ r g c.fixed hx hl hu' hφ hf hstrong hlin).1
  have:=Direct18.straight_of_single hτ r g hx hl hφ hf hdir hm
  omega
 exact regular hτ r g hx hl hφ hf hstrong hd hdeg (hm _ hd) hbl hbh hu hbig hplan
theorem bound_plain
  (hl:Reach18.High b u (unit18*q) j)
  (hs:Reach18.Strong b u (unit18*q) j)
  (h₀:Reach18.Linear b u (unit18*q) j 6 1)
  (hbl:8≤b)(hbh:b≤39)(hu:7≤u)(hu':u≤17)(hbig:8<u→ Large)
  (hplan:Plans b u (unit18*q) j):Bound18 b u q:=
 bound hl (fun _ _=>YClip18.Strong.plain hs) (fun _ _=> .inl (YClip18.Linear.plain h₀))
  hbl hbh hu hu' hbig hplan
end Flux18
end Aster71.Swell
end
end
section
/-! Combining the angular ledger with physical trimming. -/
namespace Aster71.Swell.Flux18
open Finset Module Contact Banner Biv Raw Deck
open scoped Classical
local notation "Coord" => Fin 4
variable{k E Φ ι:Type} [Field k][Field E][Field Φ][Algebra E Φ]
  [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {φ:MvPolynomial Coord E →ₐ[E] Φ}{H:Form k}{D:Polynomial k}
  {π:Labels k →ₗ[k] Labels k}{pin msg:ι→k}{μ:ι→ℕ}
  {o:Tiers}{N:ℕ→ℕ→Bool}{L:ℕ→ℕ}{P:ℕ→ Polynomial Φ→ Prop}
  {a w b l t d n y:ℕ}
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
theorem trimmed
  (hr:finrank E (roof φ l a w (w+1))≤b)
  (htest:Ledger18.test o N L b l t=true)
  (hbound:∀i y,N i y=true→ ∀U:Submodule E (Polynomial Φ),U≤roof φ l a w (w+1) →
    (∀h∈U,h≠0→ ¬P i h)→finrank E U≤L i)
  (hend:∀h∈roof φ l a w (w+1),h≠0→ P t h)
  (hp:YClip18.Ledger φ pin msg μ H D π l a w d n y o.cap→False):
  ∃i y,N i y=true∧ ∃h∈towerSpace φ pin msg μ H D π l a w d n y,
   h∈roof φ l a w (w+1)∧h≠0∧P i h:=by
 let W:=fun r=>towerSpace φ pin msg μ H D π l a w d n r
 have hw:Antitone W:=by
  intro i j hij
  exact slower hij
 have hle (r:ℕ):W r≤roof φ l a w (w+1):=by
  apply Submodule.span_le.mpr
  rintro _ ⟨h,hh,rfl⟩
  exact project_cap φ (physically_le (archive_le hh.1))
 have hfin (r:ℕ):Module.Finite E (W r):=Submodule.finiteDimensional_of_le (hle r)
 simp only[Ledger18.test,Bool.and_eq_true,decide_eq_true_eq] at htest
 obtain⟨⟨ht,hpath⟩,hcost⟩:=htest
 by_contra! hbad
 have hc:∀i y,N i y=true→finrank E (W y)≤L i:=
  fun i y h=>hbound i y h _ (hle y) (fun v hv he=>hbad i y h v hv (hle _ hv) he)
 have hi:=(Submodule.finrank_mono (hle 0)).trans hr
 have hsum:=(Ledger18.integrate hfin hw hi hpath hc).2.trans hcost
 rw[Nat.Ico_zero_eq_range] at hsum
 refine hp ⟨o.z,_,hsum,?_,?_⟩
 · intro r _ U hu _ _
   letI:=hfin r
   exact Submodule.finrank_mono hu
 intro h hh h₀
 by_contra hn
 exact hbad t _ ht _ hh h₀ hn (hend _ h₀ hn)
end Aster71.Swell.Flux18
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Swell.Angular18
open Finset Module Biv Contact Census Plane Pool Deck Gauge MvPolynomial Koala73.Geometry Koala73.Loom
open Banner Raw Divisor18
open scoped Classical
local notation "Coord" => Fin 4
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}{P₀:MvPolynomial Coord E}
 {d₀:Derivation ℤ E E}{δ₀:Derivation ℤ Φ Φ}
 {a b u w n i p l j m e c d:ℕ}{f h:Polynomial Φ}{V:Submodule E (Polynomial Φ)}
 {o:Tiers}{row:Lane18}
variable{q trim:ℕ}
variable{k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][Infinite E][CharP Φ 2130706433]
 {R H:Form k}{D:Polynomial k}{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
 {π:Labels k →ₗ[k] Labels k}{δ:ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
theorem interpolate_trimmed(hh:Raw.Atom R H)(hD:0<D.natDegree)
  (S:Axis k)(hlarge:w≤a)(hsmall:w-Raw.index H≤a-H.totalDegree)
  (hf:∀i,Precision (pin i) (msg i) H (μ i))(hc:Fintype.card ι=262144)
  (hφ:principal φ (toE H))(hr:Fractions φ.toRingHom)
  (hn:φ (pderiv 3 (toE H))≠0)(hd:Follows φ (toE H) d₀ δ₀)
  (hv:(toE H).totalDegree<2130706433)
  (hfit:Fits φ (toE H) δ₀ row.q c d)(hcheck:test o row d c H.totalDegree (Raw.index H) a w l e p=true)
  (hM:YClip18.Funding H.totalDegree (Raw.index H) (YClip18.excess H) trim (altitude (131071+D.natDegree) H)
   D.natDegree l a w m e δ o.cap):
  ∃i y,Lane18.nodeTest row H.totalDegree (Raw.index H) a w l e p i y=true ∧
   ∃h∈towerSpace φ pin msg (fun i=>m-e*μ i) H D (S.swap l) l a w (131071+D.natDegree)
   (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a) y,
   h∈roof φ l a w (w+1)∧h≠0∧Guarded E δ₀ h i:=by
 have h₁:=YClip18.ledger_forbid hh hD S hf hc hφ hM
 have hne:(toE H)≠0:=base_ne hh.prime.ne_zero
 have h₂:(toE H).totalDegree≤a:=(base_degree _).le.trans hM.bounds.1
 have h₃:idx (toE H)≤w:=(base_index _).le.trans hM.bounds.2
 have h₄:w-idx (toE H)≤a-(toE H).totalDegree:=by rw[base_degree,base_index];exact hsmall
 simp only[test,Bool.and_eq_true,decide_eq_true_eq] at hcheck
 obtain⟨⟨he,hc',hl⟩,hcheck⟩:=hcheck
 have hsm:12*(toE H).totalDegree*a<2130706433:=by rwa[base_degree]
 have htest:Lane18.nodeTest row H.totalDegree (Raw.index H) a w l e p
   (last d row.q (Raw.index H) w) o.z=true:=by
  have htest:=hcheck
  simp only[Ledger18.test,Bool.and_eq_true] at htest
  exact htest.1.1
 have hpos:0<last d row.q (Raw.index H) w:=by
  simp only[Lane18.nodeTest,Bool.and_eq_true,decide_eq_true_eq] at htest
  exact htest.1.1.1
 refine Flux18.trimmed (P:=fun i h=>Guarded E δ₀ h i)
  ?_ hcheck ?_ ?_ h₁
 · rw[roof,palette_dim,Angle18.rank_main hφ hne h₂ h₃ hlarge h₄,base_degree,base_index]
   exact le_rfl
 · intro i y hnode S hs hbad
   have hi:0< i:=by
    simp only[Lane18.nodeTest,Bool.and_eq_true,decide_eq_true_eq] at hnode
    exact hnode.1.1.1
   have hx:=dual hi (hl.trans (by decide:4000000<2130706433)) hφ hr hn hne h₂ h₃
    hlarge h₄ hs (fun v hv' hz=>detect hφ hr hn hd hv hfit hi hsm hl (hs hv') hz (hbad v hv' hz))
    hfit.low hfit.high hfit.lower hfit.upper
   rwa[base_degree,base_index] at hx
 intro h h₀ hz
 by_contra hbad
 have hh:=detect hφ hr hn hd hv hfit hpos hsm hl h₀ hz hbad
 rw[base_index] at hh
 exact endpoint hφ hr hn hfit.high h₀ hz hh
end Aster71.Swell.Angular18
end
