import ProximityPrize.SubmissionLower.EntryWidePair
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol Layers Contact.JointSeed
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{E:Type} [Field E][Infinite E][CharP E 2130706433]
 {d:Derivation ℤ E E}{P:Ideal (MvPolynomial Coord E)}
 {T:Finset K}{y:K→ Coord→E}{B:Box Coord}{b w v l:ℕ}{c:ℚ}
 {H Q R:MvPolynomial Coord E}{x:Coord→E}
variable{r:ℕ}
def NoFlat(y:K→ Coord→E)(T:Finset K)(v:ℕ):Prop:=
 ∀F:MvPolynomial Coord E,F.totalDegree≤292→ WeightCap Fin.val (v-1) F →
  3∉F.vars→(∀z∈T,eval (y z) F=0)→F=0

/-- As long as the derivative remains in P, another vertical derivative
is available. A plane equation would contradict the restriction on T. -/
theorem Trace.descend(h:Trace B P T y l 291 v r)
  (hf:NoFlat y T v)(hq:Q∈P)(hQ:Law Q 3 b w)(hi:3∈Q.vars)
  (hb:b≤292)(hw:w≤v+2)(hder:Derived d H Q):
  ∃F,Law F 3 b w∧Derived d H F∧F∈P∧pderiv 3 F∉P:=by
 induction b using Nat.strong_induction_on generalizing Q with
 | ind b ih=>
  by_cases ht:pderiv 3 Q∈P
  · have hn:=active_partial (hQ.ordinary.trans_lt
     (show b<2130706433 by omega)) hi
    have hd:=total_of_cap ((WeightCap.of_total hQ.ordinary).pd 3)
    have ha:3∈(pderiv 3 Q).vars:=by
     by_contra he
     apply hn
     refine hf _ (hd.trans (by omega)) ((hQ.index.pd 3).mono ?_) he ?_
     · change w-3≤v-1
       omega
     intro z hz
     rw[←aeval_eq_eval]
     exact h.sites z hz _ ht
    have hp:0<b:=
     (Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hi)).trans_le
      ((degreeOf_le_totalDegree ..).trans hQ.ordinary)
    have hg:Law (pderiv 3 Q) 3 (b-1) w:=
     ⟨hd,(hQ.index.pd 3).mono (Nat.sub_le ..),fun _ _=>by omega⟩
    obtain⟨F,hF,hF',hmem,hd'⟩:=ih (b-1) (by omega) ht hg ha (by omega) (hder.pd 3)
    exact⟨F,⟨hF.ordinary.trans (Nat.sub_le ..),hF.index,hF.upper⟩,hF',hmem,hd'⟩
  exact⟨Q,hQ,hder,hq,ht⟩

theorem Trace.forced (h:Trace B P T y l 291 v r)
  (hr:95000≤r) (hl:l≤r) (hv:93≤v)
  (hj : ∀ z∈T,Aligned d (y z) 3) (hinj:Set.InjOn (fun z => y z 0) (T:Set K))
  (hf:NoFlat y T v) (hs:Jammed d y T v)
  (hH:H∈P) (hL:Law H 3 b w) (hi:3∈H.vars)
  (hb:b≤292) (hw:w≤v+2) :
  ∃ Q,Law Q 3 b w∧Derived d H Q∧Q∈P∧pderiv 3 Q∉P ∧
   pderiv 3 (pderiv 3 Q)∉P ∧
   (affineDegree P≤1470000 →
    Tangent ((Stationary.fast d Q).differential d) P ∧
    Tangent ((scalarMotion d Q).differential d) P):=by
 obtain ⟨Q,hQ,hd,hq,hD⟩:=h.descend hf hH hL hi hb hw (Derived.base (d:=d))
 have hd':=hQ.ordinary.trans hb
 have hw':=hQ.index.mono hw
 have hq' (z:K) (hz:z∈T):eval (y z) Q=0:=by
  rw [←aeval_eq_eval];exact h.sites z hz Q hq
 refine ⟨Q,hQ,hd,hq,hD,?_,?_⟩
 · intro h₂
   apply hD
   refine h.contains (h.speeds.ordinary_charge _) (t:=1) (by decide) ?_ ?_
   · have ha:=total_of_cap ((WeightCap.of_total hd').pd 3)
     change (pderiv 3 Q).totalDegree≤292-1 at ha
     omega
   intro z hz
   rw [thick_one,aeval_eq_eval]
   refine hs.obstructs hj hq' hd' hw' (R:=0) (Submodule.zero_mem _) ?_ z hz
   intro i hi'
   have he:eval (y i) (pderiv 3 (pderiv 3 Q))=0:=by
    rw [←aeval_eq_eval]
    exact h.sites i hi' _ h₂
   rw [map_zero,he,zero_mul]
 intro hdeg
 have hm:Controlled B ((Stationary.fast d Q).differential d) T y 291 v:=by
  have h₁:(Stationary.fast d Q).Small B.S 291:=by
   rw [h.speeds.first]
   exact Stationary.ordinary d hd' (by decide) (by decide)
  have h₂:(Stationary.fast d Q).Small B.T v:=by
   rw [h.speeds.second]
   exact Stationary.index d hw' (by omega)
  refine ⟨fun {_ _} hf => ⟨h₁.growth hf.first,h₂.growth hf.second⟩,?_⟩
  intro z hz
  exact Tangent.thickened ((hj z hz).unscaled (hq' z hz)) 1
 have ht:=h.tangent_pair hm hdeg (by decide) hv hr hl hinj
 exact ⟨ht,ht.scale_fast⟩

end Aster71
end
#print axioms Aster71.Trace.forced
