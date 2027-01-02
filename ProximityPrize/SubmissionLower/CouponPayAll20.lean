import ProximityPrize.SubmissionLower.CouponFlexGrants20
import ProximityPrize.SubmissionLower.CouponRateA20
import ProximityPrize.SubmissionLower.CouponRateB20
import ProximityPrize.SubmissionLower.CouponRateC20
import ProximityPrize.SubmissionLower.CouponStripA20
import ProximityPrize.SubmissionLower.CouponStripB20
import ProximityPrize.SubmissionLower.CouponStripC20
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 48000
set_option synthInstance.maxHeartbeats 180000
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace a6D.adI.Q5
open Finset MvPolynomial
open scoped Classical
variable{K I J R E τ:Type} [Field K][Infinite K][Field E][Fintype I][Fintype J][Fintype R]
variable{F:dTU K}{h x a b Yr:ℕ}
theorem nfk{h x E S a b:ℕ}
  (hl:968≤h)(hu:h≤1336)(he:E≤2*h)
  (ha:a≤80)(hb:b≤19)(hs:50*S+71*E≤50*(2*262144+3*(131071+h)+800)+71*x)
  (ht:S≤6*262144):
  let k:=(131071+h)
  let U:=(16223115+244*h)
  let V:=U+34-5*k
  aK5 h E (volume k U 33) (volume k (V-min x 470000) 32) S
   1065353216 12123 a b 157 151 103802 101332 2376 199189 177463 3366:=by
 intro k U V
 have hG:=a6o hl hu (min_le_right x 470000)
 dsimp only at hG
 unfold aK5
 unfold V U k
 apply enlarge (r:=80) (s:=19) _ ha hb
 all_goals omega
theorem nff{a b:ℕ}(ha:a≤80)(hb:b≤19):
  1065353215+33*a<2130706433 ∧
  2305*(1065353215+33*a+2130706433*(12122+33*b))+256+2130706433*2900*b <
   682*100000000000000:=by omega
theorem nfg(z:Sites K I J R h)
  (u:aj0 F 5 6 (131071+h) (16223115+244*h) 33 1065353216 12123 a b)
  (hl:968≤h)(hu:h≤1336)(ha:a≤80)(hb:b≤19)
  (hx:5*(131071+h)-1+x≤Yr)
  (hs:50*z.adO u+71*z.dWK F≤50*(2*262144+3*(131071+h)+800)+71*x):
  z.dYI u 91 122 Yr:=by
 intro f hf
 obtain⟨hr,hp,hv,hc⟩:=a9o
 have hU:(16223115+244*h)/(131071+h)+33=157:=by rw[dYX hl hu]
 have hC:=nfk hl hu (z.dWL F) ha hb hs (z.dYL u)
 dsimp only at hC
 have hz:=z.aOF u f hf (by omega) hU (by decide:157=6+151)
  (M:=91) (j:=122) (c:=3366) (by decide) (by decide) hr hp hv hc awu hC
 refine lt_of_le_of_lt ?_ hz
 apply Nat.add_le_add_right
 apply Nat.mul_le_mul_right
 apply Nat.mul_le_mul_right
 exact dTT _ _ (by omega)
theorem nfi(z:Sites K I J R h)
  (hl:968≤h)(hu:h≤1336)(hF:Prime F)
  (hz:degreeOf 2 F=1)(hq:F.support.sup jet=5)
  (ha:degreeOf 3 F≤80)(hb:degreeOf 4 F≤19)
  (hx:5*(131071+h)-1+x≤altitude (131071+h) F)
  (hs:∀r:I→ℕ,z.dWt F 6 r→50*(∑i,r i)+71*z.dWK F≤50*(2*262144+3*(131071+h)+800)+71*x)
  (φ:Polynomial K →+* E)(hφ:Function.Injective φ)
  (Δ:Finset τ)(g:τ→ Polynomial K)(s:τ→K)
  (hg:∀t∈Δ,(g t).natDegree≤(131071+h))
  (hon:∀t∈Δ,sample (g t) (s t) (s t^2130706433) F=0)
  (akt:∀t∈Δ,z.aAN 178276 (s t) (s t^2130706433) (g t))
  {w:ℚ}(hquote:Quote Δ (fun t=> ![φ (Polynomial.C (s t)),φ (g t)]) w)
  (hw:0≤w)(hmax:w*256≤1/50):
  Δ.card+2130706433*2900*degreeOf 4 F<682*100000000000000:=by
 have hh:=dYX hl hu
 have u:=aj0.of_prime (q:=4) (A:=1065353216) (B:=12123)
  (k:=(131071+h)) (U:=(16223115+244*h)) (m:=33) hF hz hq (by omega) (by omega) (by omega)
 have ad3:=nfg z u hl hu ha hb hx (hs _ (z.dY5 u))
 obtain⟨hwide,hfee⟩:=nff ha hb
 have hh':(16223115+244*h)/(131071+h)+33*4=256:=by omega
 have hc:=z.dZi (q:=4) u hF hz hq ad3 (by omega) (by decide)
  (by decide) (by decide) hwide φ hφ Δ g s hg hon akt (by omega)
  hquote hw (by rw[hh'];norm_num;exact hmax)
 rw[hh'] at hc
 omega
end a6D.adI.Q5
namespace ahk.Geo.ahm.ahl.dZP
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open baw.Lift baw.avW.Mixed
open ahk.Geo.ahm.Interp a6D.adI
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:a5j}{w:K}{Γ U₀:Finset K}
variable{d:ℕ}{r:I→K}{B₀ V:Polynomial K}{F₀:a5j}{a:ℕ}
theorem aeT.d5m(q:aeT r g U₀ B₀ V F₀ a w Γ P F d H)
  (hor:¬ d5j.Orthogonal F H)(ha':bbf F≤80)(hb':bbg F≤19):
  Γ.card<682*100000000000000:=by
 have hl':=q.hl
 have hu:=q.hu
 have graph:=q.graph
 have law:=q.law
 have hx:=q.hx
 have hy:=q.hy
 have ch:=q.ch
 have agree:=q.agree
 have hs:=q.hs
 obtain⟨c,hc,hprop⟩:=graph.lift.dS9 graph.dS9
 obtain⟨f₀,hprime,⟨w₀,hw,htr⟩,hz,h₃,h₄,hq,hon⟩:=
  Interp.descend (H:=H) law hy q.on₀ hc hprop
 have hsmall:=nfh hor law graph hx hy dV4 hprime hz hw htr
 rw[hx] at hq
 let m:=max 970 (B₀.natDegree-a)
 have hl:968≤ m:=by unfold m;omega
 have hu':m≤1336:=by unfold m;omega
 have heq:B₀.natDegree≤a+m:=by unfold m;omega
 have hm:m<K1.p:=hu'.trans_lt (show 1336<K1.p by decide)
 obtain⟨D,hn,hg,hh⟩:=nfl (h:=m) ch agree hm (by omega) heq
 let z:=nfj D hm hn r
 let k:=131071+m
 have hf:=dXN hz hq k (by unfold k;omega)
 let x:=altitude k f₀-(5*k-1)
 have hX:altitude (131071+m) f₀=5*(131071+m)-1+x:=(Nat.add_sub_of_le hf).symm
 letI:NeZero (2:a6C.L):=⟨by
  intro h2
  have h2':=(CharP.cast_eq_zero_iff a6C.L K1.p 2).mp (by simpa using h2)
  exact(show ¬ K1.p∣2 by decide) h2'⟩
 have order:=z.dW4 hl hu' hprime hz hq hX hsmall
 have bound:=Q5.nfi z hl hu' hprime hz hq (h₃.trans_le ha') (h₄.trans_le hb')
  hX.ge order dV3 dV4 Γ (fun t=>a6C.a7X (g t))
  (abZ w) (fun t ht=>hg t (hs ht)) hon (fun t ht=>hh t (hs ht))
  (dRh.nfe.dV6 ch agree heq (by unfold m;omega) hs)
  (by decide+kernel) (by decide+kernel)
 exact lt_of_le_of_lt (Nat.le_add_right _ _) bound
end ahk.Geo.ahm.ahl.dZP
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.ahl.dZP
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open baw.Lift baw.Lift.d3g baw.avW.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:a5j}{w:K}{Γ U₀:Finset K}
variable{d:ℕ}{r:I→K}{B₀ V:Polynomial K}{F₀:a5j}{a:ℕ}
theorem aeT.d5g(z:aeT r g U₀ B₀ V F₀ a w Γ P F d H)
  (ha:bbf F≤80)(hb:20≤bbg F)(he:bbg F≤24):
  Γ.card<682*100000000000000:=by
 have hv:=(d3j z.ch z.hl z.hu).1
 have hl:=z.hl
 by_cases hm:d3i B₀<900
 · exact d1O.agx z ha (by omega) hb he (by omega) (by omega)
 by_cases h:21≤bbg F
 · exact(Row.extend 21 d1Q d1R).agx z ha (by omega) h he (by omega) (by omega)
 by_cases hm':d3i B₀<1086
 · exact d1P.agx z ha (by omega) hb (by omega) (by omega) (by omega)
 exact d1k.agx z ha (by omega) hb (by omega) (by omega) (by omega)
theorem aeT.quarter(z:aeT r g U₀ B₀ V F₀ a w Γ P F d H)
  (ha:bbf F≤900)(hb:25≤bbg F)(he:bbg F≤57):
  Γ.card<680*100000000000000:=by
 have hv:=(d3j z.ch z.hl z.hu).1
 exact(Row.extend 31 (Row.extend 27 d2c d2d) (Row.extend 42 d2e d2f)).agx
  z ha (by omega) hb he (by omega) (by omega)
theorem aeT.lower(z:aeT r g U₀ B₀ V F₀ a w Γ P F d H)
  (ha:bbf F≤900)(hb:58≤bbg F)(he:bbg F≤80):
  Γ.card<540*100000000000000:=by
 have hv:=(d3j z.ch z.hl z.hu).1
 exact(Row.extend 65 d2I (Row.extend 72 d2K d2L)).agx
  z ha (by omega) hb he (by omega) (by omega)
theorem aeT.upper(z:aeT r g U₀ B₀ V F₀ a w Γ P F d H)
  (ha:bbf F≤900)(hb:81≤bbg F)(he:bbg F≤100):
  Γ.card<560*100000000000000:=by
 have hv:=(d3j z.ch z.hl z.hu).1
 exact(Row.extend 90 d2M d2N).agx z ha (by omega) hb he (by omega) (by omega)
end ahk.Geo.ahm.ahl.dZP
end
end
section
namespace ahk.Geo.ahm.ahl.dZv
theorem d5k:dcu:=by
 intro e b he h₁ h₂
 rcases he with rfl | rfl
 · interval_cases b
   · exact d5o
   · exact d5p
   · exact d5q
   · exact d5r
   · exact d5s
   · exact d5t
   · exact d5u
   · exact d5v
   · exact d5w
   · exact d5x
   · exact d5y
   · exact d5z
   · exact d5A
   · exact d5B
   · exact d5D
   · exact d5E
   · exact d5F
   · exact d5I
   · exact d5K
 · interval_cases b
   · exact d5L
   · exact d5M
   · exact d5N
   · exact d5O
   · exact d5P
   · exact d5Q
   · exact d5R
   · exact d5S
   · exact d5T
   · exact d5U
   · exact d5V
   · exact d5W
   · exact d5X
   · exact d5Y
   · exact d5Z
   · exact d50
   · exact d51
   · exact d52
   · exact d53
end ahk.Geo.ahm.ahl.dZv
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ahk.Geo.ahm.ahl.dZP
open Gauss MvPolynomial abk.Geometry baw.baA baw.avW Module Finset Flow baE
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open baw.Lift baw.Lift.d3g baw.avW.Mixed
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:a5j}{w:K}{Γ U₀:Finset K}
variable{d:ℕ}{r:I→K}{B₀ V:Polynomial K}{F₀:a5j}{a:ℕ}
/-- The narrow initial segment of the quintic graph has a single common price.
For small second tag degrees, split according to the existence of an orthogonal
coordinate presentation. The two denominator degrees use the same estimate. -/
theorem aeT.a4b(q:aeT r g U₀ B₀ V F₀ a w Γ P F d H)
  (ha:bbf F≤80)(hb:bbg F≤24):
  Γ.card<682*100000000000000:=by
 by_cases hn:20≤bbg F
 · exact q.d5g ha hn hb
 have hl:bbg F≤19:=by omega
 by_cases hu:d5j.Orthogonal F H
 · exact dZv.d5l dZv.d5k dZv.d5n q hu ha hl
 · exact q.d5m hu ha hl
end ahk.Geo.ahm.ahl.dZP
end
end
end
