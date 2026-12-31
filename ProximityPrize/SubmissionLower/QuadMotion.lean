import ProximityPrize.SubmissionLower.QuadLayer
import ProximityPrize.SubmissionLower.QuadTangent
import ProximityPrize.SubmissionLower.QuadSheet
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
set_option Elab.async false
noncomputable section
namespace Aster71.Plane.Quad
open Deck Gauge Pool Finset Module
open scoped Classical Pointwise
open MvPolynomial Koala73.Geometry
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ][CharP Φ 2130706433]
variable{φ:MvPolynomial (Fin 4) E →ₐ[E] Φ}{H:MvPolynomial (Fin 4) E}
variable{δ:Derivation ℤ Φ Φ}{d₀:Derivation ℤ E E}
variable{h f:Polynomial Φ}{a b w n l k:ℕ}{G:B E}
def baseStep(d₀:Derivation ℤ E E):Derivation ℤ (A E) (A E):=
 Aster71.dr d₀ 1 ![MvPolynomial.X 1,0,0]

theorem flow_back_X(hd:Flow φ d₀ δ)(i:Fin 3):
  coeffDer δ (back φ (MvPolynomial.X i))=back φ (baseStep d₀ (MvPolynomial.X i)) +
   Polynomial.C (φ (MvPolynomial.X 2))*back φ (pderiv 1 (MvPolynomial.X i)):=by
 have h₀:δ (φ (MvPolynomial.X 0))=φ (MvPolynomial.X 1):=hd.next 0 (by decide)
 have h₁:δ (φ (MvPolynomial.X 1))=φ (MvPolynomial.X 2):=hd.next 1 (by decide)
 have ht:coeffDer δ Polynomial.X=0:=by
  ext j
  rw[coeffDer_coeff,Polynomial.coeff_X,Polynomial.coeff_zero]
  split<;>simp
 rw[back_X,baseStep,Aster71.dr_X]
 fin_cases i<;>simp[pderiv_X,Pi.single_apply,coeffDer_C,h₀,h₁,ht,back_X]

theorem flow_vertical{F:Subfield Φ}(hη:Flow φ d₀ δ)
  (hc:∀c,algebraMap E Φ c∈F)
  (hy₀:φ (MvPolynomial.X 0)∈F)(hy₁:φ (MvPolynomial.X 1)∈F)
  (hinj:Function.Injective (frontMap φ))
  (hm:f.Monic)(hf₀:¬ ∀i,IsAlgebraic F (f.coeff i))
  (hH:φ H=0)(hy:degreeOf 3 H=2)(hr₀:RawBounds b 7 7 H)
  (hs₁:coeffDer δ f=0)
  (hx:level (some 2) G=1)(hs:f∣G.map (frontMap φ)):
  Vertical G:=by
 refine⟨baseStep d₀,?_⟩
 refine vertical_identity hc hy₀ hy₁ hinj hm hf₀ hH hy hr₀ (baseStep d₀)
  (coeffDer δ) ?_ (flow_back_X hη) ?_ hs₁ hx hs
 · intro c
   rw[back_C,coeffDer_C,hη.start,baseStep,Aster71.dr_C,one_mul,back_C]
 · rw[coeffDer_C]
   exact congrArg Polynomial.C (hη.next 2 (by decide))

theorem moving_denominator(hp:Banner.principal φ H)
  (hφ:Fractions φ.toRingHom)(hn:φ (pderiv 3 H)≠0)
  (hd:Follows φ H d₀ δ)(hv:H.totalDegree<2130706433)
  (ht:H.totalDegree*a<2130706433)
  (hb:H.totalDegree≤b)(hi:H.weightedTotalDegree Fin.val≤7)
  (hy:H.degreeOf 3=2)
  (hh:h≠0)(hr:h∈Banner.roof φ l a w (n+1))
  (hf:f∈parts h)(he:coeffDer δ f=0)
  (hg:¬ ∀i,IsAlgebraic E (f.coeff i))
  (hx:level (some 2) G=1)(hs:f∣G.map (frontMap φ)):
  Vertical G:=by
 obtain⟨η,hη,hδ⟩:=has_flow hd hn
 have hf₀:¬ ∀i,IsAlgebraic (base φ 2).toSubfield (f.coeff i):=by
  intro ha
  apply hg
  intro i
  have hz:δ (f.coeff i)=0:=by rw[←coeffDer_coeff,he,Polynomial.coeff_zero]
  exact constant_of_fixed hp hφ hn hd hv (ribbon_total hφ hh hf hr i)
   (copies_pos hf) ht (ha i) hz
 have hr₀:RawBounds b 7 7 H:=
  rawBounds_of_caps hb hi ((Banner.width_bound H).trans hi)
 have ha₀:Function.Injective (frontMap φ):=by
  intro p q hpq
  exact sub_eq_zero.mp (front_linear_independent φ (fun F he=>(hp F).mp he) hy 0 (p-q)
   (by rw[map_zero,zero_mul,zero_add,map_sub,hpq,sub_self])).2
 have hs₁:coeffDer η f=0:=by
  ext i
  rw[coeffDer_coeff,Polynomial.coeff_zero]
  exact hδ _ (by rw[←coeffDer_coeff,he,Polynomial.coeff_zero])
 exact flow_vertical (E:=E) (Φ:=Φ) (φ:=φ) (F:=(base φ 2).toSubfield)
  (G:=G) (H:=H) (f:=f) hη (fun x=>(base φ 2).algebraMap_mem x)
  (base_axis (ι:=2) (j:=0) φ ⟨by decide,by decide⟩)
  (base_axis (ι:=2) (j:=1) φ ⟨by decide,by decide⟩) ha₀
  (good hh hf).2.1 hf₀ ((hp H).mpr dvd_rfl) hy hr₀ hs₁ hx hs

end Aster71.Plane.Quad
end
