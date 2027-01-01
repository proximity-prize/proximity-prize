import ProximityPrize.SubmissionLower.ContactOrders
import ProximityPrize.SubmissionLower.ContactFactor
import ProximityPrize.SubmissionLower.SitePole
import ProximityPrize.SubmissionLower.WideSupply
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace Iris71.Geo.Radial
set_option backward.isDefEq.respectTransparency false
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Flow Ruling
open scoped Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
local notation "η" => algebraMap V₃ Scalar
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
namespace Quintic
variable{F:R}{H:Raw}{G:Root F}{a b:ℕ}
theorem rational_graph_witness[Fact (Irreducible (plane F))]
  (law:Law F (jetH H) (topH H) (botH H) G)(hf:F∣includeRaw H)(hh:Flow.Fits H 5 1 a b):
  ∃L T den num:V₃,Data F H G a b L T den num ∧
   includeRaw H=rename baseSlots L*MvPolynomial.X 1+rename baseSlots (-T) ∧
   L∣den*T^2*pderiv 0 L:=by
 obtain⟨L,T,h,hl,ht⟩:=split_linear (dims_raw hh)
 have h':Flow.Fits (pderivX H) 5 1 a b:=fun e he=>hh e (support_pderivX_subset _ he)
 obtain⟨U,W,hs,hu,hw⟩:=split_linear (dims_raw h')
 have hr:=eq_root hf h
 have hn:=numerator_eval h hs hr
 have hb:=bottom_eq h
 have hd:=law.bottom_ne
 rw[hb,residue_base] at hd
 have hm:(2:V₃)*L≠0:=by intro hz;rw[hz,map_zero] at hd;contradiction
 have hL:=right_ne_zero_of_mul hm
 have hnum:=numerator_bound hl ht hu hw
 obtain⟨den,num,g,hcop,hden,hN⟩:=
  UniqueFactorizationMonoid.exists_reduced_factors _ hm (numerator L T U W)
 have hgd:g*den≠0:=by rwa[hden]
 have hg:=left_ne_zero_of_mul hgd
 have hde:=right_ne_zero_of_mul hgd
 have hhg (x:Fin 3):degreeOf x g+degreeOf x den=degreeOf x L:=by
  rw[←degreeOf_mul_eq hg hde,hden,degreeOf_mul_eq (left_ne_zero_of_mul hm) hL,
   show(2:V₃)=C (2:Ω) by rw[map_ofNat],degreeOf_C,zero_add]
 refine⟨L,-T,den,num,?_,by rw[neg_neg];exact h,cleared_derivative L T U W g den num hden hN⟩
 refine⟨hL,hde,hcop,hr,?_,?_,hl,fun x=>by rw[degreeOf_neg];exact ht x,?_,?_⟩
 · have hbal:=law.balance.equation
   rw[hb,residue_base] at hbal
   have h₀:inject F L≠0:=inject_ne hL
   have h₁:inject F den≠0:=inject_ne hde
   have h₂:inject F g≠0:=inject_ne hg
   rw[map_div₀]
   change (inject F L^2)⁻¹*(inject F num/inject F den)=G
   apply mul_left_cancel₀ (pow_ne_zero 2 h₀)
   rw[mul_inv_cancel_left₀ (pow_ne_zero _ h₀),div_eq_iff h₁]
   apply mul_left_cancel₀ h₂
   rw[←map_mul,hN,hn,neg_mul_eq_mul_neg,←hbal,←hden,map_mul]
   ring
 · intro z hz
   have hactive:=hz.active
   rw[hb,eval_base,←hden,map_mul] at hactive
   exact right_ne_zero_of_mul hactive
 · intro x
   have:=hhg x
   have:=hl x
   omega
 intro x
 by_cases he:num=0
 · simp[he]
 have hh':=hnum x
 rw[←hN,degreeOf_mul_eq hg he] at hh'
 have:=hhg x
 omega
end Quintic
end Iris71.Geo.Radial
end
noncomputable section
namespace Iris71.Geo.Radial.Quintic
set_option backward.isDefEq.respectTransparency false
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Flow
open Koala29.Contact Koala29.Contact.Rational
section
open scoped Polynomial Classical
local notation "V₃" => MvPolynomial (Fin 3) Ω
variable{P:Ideal R}{F:R}{H:Flow.Raw}{G:Root F}
 [Fact (Irreducible (plane F))]
set_option maxHeartbeats 1900000
set_option maxRecDepth 15000
theorem Data.classify{L T den num:V₃}{a b:ℕ}{k:Type} [Field k]{φ:Polynomial k →+* Ω}
  {f:Koala29.Contact.Global k}{w:Ω}
  (g:Data F H G a b L T den num)
  (hlin:includeRaw H=rename baseSlots L*MvPolynomial.X 1+rename baseSlots (-T))
  (hdv:L∣den*T^2*pderiv 0 L)
  (hsmall:degreeOf 0 den≤2)
  (graph:InGraph P F H)
  (hφ:Function.Injective φ)
  (hprime:Prime f)(hz:degreeOf 2 f=1)
  (hw:w≠0)(htr:transfer φ f=MvPolynomial.C w*F):
  SmallFactors (bi k (Koala29.Contact.layer 1 f)):=by
 obtain⟨u,hu,he⟩:=graph.lift.proportional graph.proportional
 exact classify_linear (coeffEmbed_inj φ hφ)
  (fun n hn hn'=>Flow.nat_ne hn (by unfold p7000;omega))
  hw hu htr he hlin (bi_transfer φ hz) (relation hprime hz)
  g.lead g.live hdv (g.lead_bound 0) hsmall
end
section
open scoped Classical
variable{P:Ideal R}{F:R}{H:Flow.Raw}{d:ℕ}
set_option maxHeartbeats 1700000
theorem factors_of_narrow{k:Type} [Field k]{φ:Polynomial k →+* Ω}
  {f:Koala29.Contact.Global k}{w:Ω}
  (hor:¬ Wide.Orthogonal F H)(l:PlaneLaw P F d)(graph:InGraph P F H)
  (hx:planeX F=5)(hy:planeY F=1)
  (hφ:Function.Injective φ)(hprime:Prime f)(hz:degreeOf 2 f=1)
  (hw:w≠0)(htr:transfer φ f=MvPolynomial.C w*F):
  SmallFactors (bi k (Koala29.Contact.layer 1 f)):=by
 obtain⟨G,law⟩:=make_law l graph (by omega)
 letI:Fact (Irreducible (plane F)):=⟨law.irred⟩
 have h:=graph.lift.fits law.free
 rw[hx,hy] at h
 obtain⟨L,T,den,num,g,hlin,hdv⟩:=rational_graph_witness law graph.proportional h
 have hsmall:degreeOf 0 den≤2:=by
  by_contra! hbad
  exact hor ⟨G,law,L,T,den,num,g,hbad⟩
 exact g.classify hlin hdv hsmall graph hφ hprime hz hw htr
end
end Iris71.Geo.Radial.Quintic
end
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Wide.Catalog
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open Iris71.Geo.Radial.Interp Koala29.Contact
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:Decoders}{s:K}{Γ U₀:Finset K}
variable{d h:ℕ}{r:I→K}{B₀ V:Polynomial K}{f:Decoders}{a:ℕ}
theorem small_price(hor:¬ Orthogonal F H)(cutoff:981≤h)(hu:h≤1256)
  (hx:planeX F=5)(hy:planeY F=1)
  (ha':planeA F≤11000)(hb':planeB F≤80)(on₀:On g s P Γ)
  (hs:Γ⊆U₀)(ch:Chord r g U₀ B₀ V f a s)
  (agree:∀z∈U₀,178295≤(marks r (g z)).card)
  (he:(a+953≤B₀.natDegree∧1075≤B₀.natDegree+a)∧h≤B₀.natDegree+a∧B₀.natDegree≤a+h)
  (law:PlaneLaw P F d)(graph:InGraph P F H)(light:TwoLight P):
  Γ.card<730*100000000000000:=by
 obtain⟨c,hc,hprop⟩:=graph.lift.proportional graph.proportional
 obtain⟨f₀,hprime,⟨w,hw,htr⟩,hz,h₃,h₄,hq,hon⟩:=
  Interp.descend (H:=H) law hy on₀ hc hprop
 have hsmall:=factors_of_narrow hor law graph hx hy includePoly_injective hprime hz hw htr
 rw[hx] at hq
 let m:=max 970 (B₀.natDegree-a)
 have hl:968≤ m:=by unfold m;omega
 have hu':m≤1256:=by unfold m;omega
 have heq:B₀.natDegree≤a+m:=by unfold m;omega
 have hm:m<K1.p:=hu'.trans_lt (show 1256<K1.p by decide)
 obtain⟨D,hn,hg,hh⟩:=sites_available (h:=m) ch agree hm (by omega) heq
 let z:=poleSites D hm hn r
 let k:=131071+m
 have hf:=altitude_floor hz hq k (by unfold k;omega)
 let x:=altitude k f₀-(5*k-1)
 have hX:altitude (131071+m) f₀=5*(131071+m)-1+x:=(Nat.add_sub_of_le hf).symm
 letI:NeZero (2:K1_14.L):=⟨by
  intro h2
  have h2':=(CharP.cast_eq_zero_iff K1_14.L K1.p 2).mp (by simpa using h2)
  exact(show ¬ K1.p∣2 by decide) h2'⟩
 have order:=z.quintic hl hu' hprime hz hq hX hsmall
 have bound:=Q5.no6K z hl hu' hprime hz hq (h₃.trans_le ha') (h₄.trans_le hb')
  hX.ge order includePoly includePoly_injective Γ (fun t=>K1_14.liftPoly (g t))
  (centered s) (fun t ht=>hg t (hs ht)) hon (fun t ht=>hh t (hs ht))
  (quote_from_chord ch agree heq he.1 (by unfold m;omega) (by unfold m;omega) hu' hs) (naY4 m) (cap_weight hu')
 exact lt_of_le_of_lt (Nat.le_add_right _ _) bound
end Iris71.Geo.Radial.Quintic.Wide.Catalog
end
section
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
noncomputable section
namespace Koala29.Contact
open Finset MvPolynomial
open scoped Classical
variable{K I J R E τ:Type} [Field K][Infinite K][Field E][Fintype I][Fintype J][Fintype R]
variable{F:Global K}{h x:ℕ}
namespace Q5
end Q5
end Koala29.Contact
end
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Wide.Catalog
open Gauss MvPolynomial Koala73.Geometry Atlas71.Multi Atlas71.Physical Module Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Lift Atlas71.Physical.Mixed
open Iris71.Geo.Radial.Interp Koala29.Contact
open scoped Classical
variable{P:Ideal R}{F:R}{H:Raw}{g:Decoders}{s:K}{Γ U₀:Finset K}
variable{d h:ℕ}{r:I→K}{B₀ V:Polynomial K}{f:Decoders}{a:ℕ}
end Iris71.Geo.Radial.Quintic.Wide.Catalog
end
end
