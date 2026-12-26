import ProximityPrize.SubmissionLower.Sky083
import ProximityPrize.SubmissionLower.Sky065
set_option autoImplicit false
set_option Elab.async true
set_option maxHeartbeats 16000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71.Pressure.Deck.Adjust.Round
theorem QuartzCase8 {v : Profile} (hc : v.Condition) (hs : v.cubic) (h : ¬Covered v false)
    (h11 : Row.Holds ⟨362466,0,-60204,66066,3379,71400,-19669,-8181,7263205179⟩ v)
    (h23 : Row.Holds ⟨335097,0,-200772,-153126,-220050,310596,9503,-41077,40460155850⟩ v)
    : False := by
  have b := base v hc
  have t := cubic_row v hs
  rcases miss17 hc h with h17 | h17 | h17 | h17
  · rcases miss3 hc h with h3 | h3 | h3 | h3
    · rcases miss46 hc h with h46 | h46 | h46 | h46
      · rcases miss42 hc h with h42 | h42 | h42 | h42
        · rcases miss77 hc h with h77 | h77 | h77 | h77
          · exact edge3 hc t 87299115 h42 1279 h77 916
          · rcases miss131 hc h with h131 | h131 | h131 | h131
            · exact edge3 hc t 682613051 h77 23163037 h131 8417
            · exact edge4 hc t 82909487 h42 834 h77 435805 h131 1980328
            · exact edge4 hc t 2776708761 h42 34273 h77 91706988 h131 354240
            · exact step1 hc h131 1
          · rcases miss193 hc h with h193 | h193 | h193 | h193
            · exact edge4 hc t 174571434 h42 2559 h77 12921 h193 1843
            · exact edge4 hc t 277569215 h42 3427 h77 41854 h193 9160608
            · rcases miss86 hc h with h86 | h86 | h86 | h86
              · exact edge4 hc t 872835911 h42 12793 h193 80685 h86 9217
              · exact edge4 hc t 6937786815 h42 85669 h193 608334 h86 228871931
              · rcases miss133 hc h with h133 | h133 | h133 | h133
                · exact edge4 hc t 436360269 h42 6393 h86 41048 h133 4619
                · exact edge4 hc t 69452878 h42 857 h86 6197 h133 2296164
                · rcases miss19 hc h with h19 | h19 | h19 | h19
                  · exact edge4 hc t 45539807 h46 453 h133 7562 h19 759
                  · exact edge5 hc t 311257295 h46 241 h42 3211 h133 232630 h19 11697658
                  · exact edge4 hc t 9880252 h17 197 h3 93 h19 19546
                  · exact step1 hc h19 1
                · exact step1 hc h133 1
              · exact step1 hc h86 1
            · exact step1 hc h193 1
          · exact step1 hc h77 1
        · exact QuartzCase2 hc hs h h17 h46 h42
        · exact edge4 hc t 17780830 h17 303 h46 181 h42 1078
        · exact step1 hc h42 1
      · rcases miss47 hc h with h47 | h47 | h47 | h47
        · rcases miss139 hc h with h139 | h139 | h139 | h139
          · rcases miss131 hc h with h131 | h131 | h131 | h131
            · rcases miss77 hc h with h77 | h77 | h77 | h77
              · exact edge3 hc t 8515673060 h47 126091 h77 92446
              · exact edge3 hc t 682613051 h131 8417 h77 23163037
              · exact edge4 hc t 341492704 h46 11600102 h131 4209 h77 37040
              · exact step2 hc h46 1 h77 1
            · exact edge4 hc t 8158242 h46 50409 h139 82 h131 193995
            · exact edge4 hc t 6835997593 h46 232615258 h139 84202 h131 1121741
            · exact step1 hc h131 1
          · exact edge4 hc t 163110259 h46 1006728 h47 1651 h139 3878653
          · exact edge4 hc t 683317111 h46 23243381 h47 8476 h139 74801
          · exact step1 hc h139 1
        · rcases miss147 hc h with h147 | h147 | h147 | h147
          · exact edge4 hc t 11027130 h46 56486 h47 272378 h147 109
          · rcases miss167 hc h with h167 | h167 | h167 | h167
            · exact edge4 hc t 759399950 h17 3152 h147 21656755 h167 5946
            · exact edge4 hc t 171059704 h17 1983 h46 940492 h167 3608811
            · exact edge5 hc t 323366050 h17 3925 h46 2033001 h147 7486475 h167 124297
            · exact step1 hc h167 1
          · rcases miss162 hc h with h162 | h162 | h162 | h162
            · exact edge5 hc t 330791110 h46 1693340 h47 8177232 h147 31198 h162 3313
            · exact edge5 hc t 80728351 h17 981 h46 505538 h147 26279 h162 1865982
            · exact edge5 hc t 82107848 h17 984 h46 552225 h47 1798448 h162 9998
            · exact step1 hc h162 1
          · exact step1 hc h147 1
        · exact edge4 hc t 69977152 h17 1009 h46 2248197 h47 15088
        · exact step1 hc h47 1
      · rcases miss45 hc h with h45 | h45 | h45 | h45
        · exact edge4 hc t 17778367 h17 303 h46 1536 h45 181
        · exact edge4 hc t 69843588 h17 1008 h46 5429 h45 2234993
        · exact edge4 hc t 98463019 h17 1956 h3 857 h45 41991
        · exact step1 hc h45 1
      · exact step1 hc h46 1
    · rcases miss2 hc h with h2 | h2 | h2 | h2
      · exact edge4 hc t 28264827 h17 479 h3 1220156 h2 34
      · exact edge4 hc t 228677212 h17 4011 h3 9666539 h2 239873
      · exact step2 hc h3 13 h2 1
      · exact step2 hc t 1 h2 1
    · exact step3 hc b.h7 74192 h11 1 h3 204
    · exact step1 hc h3 1
  · rcases miss39 hc h with h39 | h39 | h39 | h39
    · rcases miss44 hc h with h44 | h44 | h44 | h44
      · rcases miss29 hc h with h29 | h29 | h29 | h29
        · rcases miss40 hc h with h40 | h40 | h40 | h40
          · exact QuartzCase5 hc hs h h17 h44 h29 h40
          · rcases miss41 hc h with h41 | h41 | h41 | h41
            · exact edge4 hc t 765322399 h44 779 h40 21054704 h41 8339
            · exact edge3 hc t 725534510 h29 9054 h41 26969215
            · exact edge5 hc b.h7 59164 t 4263656 h17 164451 h29 46 h41 2968
            · exact step1 hc h41 1
          · exact edge5 hc b.h7 52926 t 3436238 h17 133738 h29 37 h40 2647
          · exact step1 hc h40 1
        · rcases miss30 hc h with h30 | h30 | h30 | h30
          · rcases miss41 hc h with h41 | h41 | h41 | h41
            · rcases miss90 hc h with h90 | h90 | h90 | h90
              · exact edge4 hc t 75304204 h44 90 h29 2368991 h90 773
              · exact edge4 hc t 80626867 h44 130 h41 823 h90 1686034
              · exact edge5 hc t 32280524 h44 47 h29 839831 h41 331 h90 7479
              · exact step2 hc t 1 h90 1
            · rcases miss182 hc h with h182 | h182 | h182 | h182
              · exact edge3 hc t 305048344 h41 10742940 h182 3283
              · exact edge3 hc t 30453478 h30 379 h182 1158760
              · exact edge5 hc t 160536587 h44 82 h29 5506748 h30 1879 h182 64428
              · exact step2 hc t 1 h182 1
            · exact edge5 hc b.h7 37951 t 1648682 h29 58445 h30 19 h41 479
            · exact step1 hc h41 1
          · rcases miss182 hc h with h182 | h182 | h182 | h182
            · exact edge4 hc t 87040476 h44 50 h30 2464894 h182 819
            · rcases miss188 hc h with h188 | h188 | h188 | h188
              · exact edge3 hc t 148540495 h182 6025069 h188 1717
              · exact edge4 hc b.h7 1940473 t 88176759 h39 876 h188 2555075
              · exact edge4 hc t 148902553 h39 1729 h182 6059569 h188 61686
              · exact step2 hc h30 1 h188 1
            · rcases miss191 hc h with h191 | h191 | h191 | h191
              · exact edge5 hc t 87084507 h44 51 h30 2466950 h182 2537 h191 814
              · exact edge4 hc t 148918599 h39 1729 h182 25650 h191 6061054
              · exact edge4 hc t 412248359 h39 4373 h29 15742010 h191 165448
              · exact step2 hc t 1 h191 1
            · exact step2 hc t 1 h182 1
          · exact edge4 hc t 3306426 h39 35 h29 126588 h30 2605
          · exact step1 hc h30 1
        · exact edge4 hc t 3346897 h17 141377 h39 35 h29 2354
        · exact step1 hc h29 1
      · exact QuartzCase7 hc hs h h17 h39 h44
      · exact edge4 hc t 3334508 h17 140333 h39 35 h44 1322
      · exact step2 hc b.h10 1 h44 1
    · rcases miss15 hc h with h15 | h15 | h15 | h15
      · exact edge4 hc b.h7 3982246 t 87448596 h39 2425973 h15 1029
      · rcases miss57 hc h with h57 | h57 | h57 | h57
        · rcases miss55 hc h with h55 | h55 | h55 | h55
          · exact edge4 hc b.h7 30023 t 36844537 h39 1053828 h55 309
          · exact edge4 hc t 1734503 h15 6913 h57 19 h55 47681
          · exact edge4 hc t 91562738 h15 3029054 h57 957 h55 5060
          · exact step2 hc h39 1 h55 1
        · exact edge4 hc t 182004283 h23 2323 h15 745482 h57 4712957
        · exact edge5 hc b.h7 85584 t 37568356 h23 467 h15 1226684 h57 22959
        · exact step3 hc b.h11 1 h17 1 h57 1
      · exact edge3 hc h23 21 h17 330272 h15 8117
      · exact step1 hc h15 1
    · exact step3 hc h23 1 h17 287710 h39 9184
    · exact step1 hc h39 1
  · exact step3 hc b.h7 63831 h11 1 h17 114
  · exact step1 hc h17 1
theorem cover_cubic {v : Profile} (hc : v.Condition) (hs : v.cubic) : Covered v false := by
  by_contra h
  have b := base v hc
  have t := cubic_row v hs
  rcases miss5 hc h with h5 | h5 | h5 | h5
  · rcases miss11 hc h with h11 | h11 | h11 | h11
    · rcases miss23 hc h with h23 | h23 | h23 | h23
      · exact QuartzCase8 hc hs h h11 h23
      · rcases miss12 hc h with h12 | h12 | h12 | h12
        · rcases miss14 hc h with h14 | h14 | h14 | h14
          · rcases miss58 hc h with h58 | h58 | h58 | h58
            · exact edge3 hc t 35132172 h23 1222591 h58 409
            · rcases miss68 hc h with h68 | h68 | h68 | h68
              · exact edge3 hc t 219508 h58 7415 h68 2
              · exact edge3 hc t 1504770 h14 23 h68 79811
              · exact edge4 hc t 83625297 h14 1156 h58 3070065 h68 27307
              · exact step3 hc h23 1 h58 1 h68 1
            · exact step2 hc h23 47 h58 1
            · exact step3 hc t 2 h23 1 h58 1
          · exact edge3 hc t 39962287 h12 503 h14 1527743
          · exact step3 hc h5 1 h23 230203 h14 5688
          · exact step2 hc h23 1 h14 1
        · exact edge3 hc t 12247712 h5 118 h12 446525
        · exact step3 hc b.h6 8 h23 24 h12 1
        · exact step2 hc h23 1 h12 1
      · exact step3 hc b.h7 54302 h11 1 h23 110
      · exact step2 hc t 1 h23 1
    · rcases miss12 hc h with h12 | h12 | h12 | h12
      · rcases miss23 hc h with h23 | h23 | h23 | h23
        · rcases miss57 hc h with h57 | h57 | h57 | h57
          · exact edge3 hc t 6185159 h11 292860 h57 98
          · exact edge4 hc t 85984448 h11 516757 h23 1167 h57 2217357
          · exact edge4 hc t 640440 h11 29854 h23 12 h57 379
          · exact step3 hc t 2 h11 1 h57 1
        · rcases miss58 hc h with h58 | h58 | h58 | h58
          · exact edge3 hc t 35132172 h23 1222591 h58 409
          · rcases miss68 hc h with h68 | h68 | h68 | h68
            · exact edge3 hc t 219508 h58 7415 h68 2
            · exact edge3 hc t 31641046 h12 489 h68 1696653
            · rcases miss14 hc h with h14 | h14 | h14 | h14
              · exact edge4 hc t 83625297 h58 3070065 h68 27307 h14 1156
              · exact edge4 hc t 40095392 h12 503 h68 3933 h14 1536568
              · exact step3 hc h5 1 h23 230203 h14 5688
              · exact step2 hc h23 1 h14 1
            · exact step3 hc h23 1 h58 1 h68 1
          · exact step2 hc h23 47 h58 1
          · exact step4 hc t 2 h11 1 h23 1 h58 1
        · exact step3 hc h5 1 h11 22736 h23 733
        · exact step3 hc b.h6 1 h11 1 h23 1
      · exact edge3 hc t 12247712 h5 118 h12 446525
      · exact step3 hc h5 1 h11 21340 h12 437
      · exact step3 hc b.h11 1 h11 1 h12 1
    · exact step3 hc b.h6 5556 b.h7 16667 h11 2
    · exact step3 hc b.h7 2 b.h10 1 h11 1
  · exact edge3 hc b.h12 4 t 257 h5 257
  · exact step4 hc b.h6 582 b.h7 1509 b.h8 79 h5 1
  · exact step4 hc b.h7 1 b.h10 2 t 1 h5 1
theorem cover_second {v : Profile} (hc : v.Condition) (hs : v.second) : Covered v false := by
  by_contra h
  have b := base v hc
  have t := second_row v hs
  rcases miss60 hc h with h60 | h60 | h60 | h60
  · rcases miss54 hc h with h54 | h54 | h54 | h54
    · rcases miss50 hc h with h50 | h50 | h50 | h50
      · rcases miss4 hc h with h4 | h4 | h4 | h4
        · exact edge5 hc b.h7 86292741 t 39869542 h60 183 h50 724 h4 18
        · exact edge5 hc b.h7 847367376 t 402024316 h60 1637 h50 7577 h4 2466524
        · exact step5 hc b.h7 2000000 t 883316 h60 7 h54 8 h4 509
        · exact step2 hc t 2 h4 1
      · rcases miss201 hc h with h201 | h201 | h201 | h201
        · exact edge4 hc b.h7 37078462 t 16886688 h50 66596 h201 301
        · exact edge3 hc t 969519 h54 42 h201 586043
        · exact edge5 hc b.h7 374057086 t 169843402 h54 3031 h50 703202 h201 1328950
        · exact step1 hc h201 1
      · exact step1 hc h50 1
      · exact step3 hc b.h6 18 t 12 h50 1
    · exact edge3 hc t 202577 h60 9 h54 103094
    · exact step4 hc b.h7 500000 t 228275 h60 4 h54 243
    · exact step3 hc b.h6 3 t 2 h54 1
  · exact edge3 hc b.h12 201 t 31039 h60 10802
  · exact step4 hc b.h6 2023 b.h7 5000 t 214 h60 1
  · exact step4 hc b.h6 2 b.h11 1 t 2 h60 1
theorem cover_thirdBound {v : Profile} (hc : v.Condition) (hs : v.thirdBound) : Covered v true := by
  by_contra h
  have b := base v hc
  have t := thirdBound_row v hs
  rcases miss52 hc h with h52 | h52 | h52 | h52
  · rcases miss94 hc h with h94 | h94 | h94 | h94
    · rcases miss95 hc h with h95 | h95 | h95 | h95
      · exact edge3 hc t 42948682 h94 697 h95 517
      · exact edge3 hc t 194653627 h94 4747 h95 7178689
      · exact edge3 hc t 4953247 h52 139 h95 3
      · exact step2 hc t 3 h95 1
    · exact edge3 hc b.h12 97 t 30233 h94 5233
    · exact edge3 hc t 4953247 h52 139 h94 3
    · exact step2 hc t 2 h94 1
  · exact edge3 hc b.h12 236 t 71358 h52 7751
  · exact step4 hc b.h6 1333171 b.h7 2000000 t 666504 h52 1
  · exact step2 hc t 1 h52 1
end Quartz71.Pressure.Deck.Adjust.Round
end

/- QuartzQuartic -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K} {E : ℕ}
namespace Fixed
variable {h : Input r g t B V F a w} (C₀ : Fixed h E)
open Projection Deck Deck.Adjust
variable (R : Cards C₀.P (frame r B V F w) C₀.q)
theorem pick (hs : 1000000000 ≤ degreeOf 3 C₀.P) :
    Round.Covered (C₀.facts R) false ∨
      C₀.Exceptional R ∧ Round.Covered (C₀.facts R) true := by
  have hc := C₀.condition R
  by_cases h₀ : Ordinary C₀ R
  · exact Or.inl (Round.cover_ordinary hc (C₀.ordinary_profile R h₀))
  by_cases h₁ : Balanced C₀
  · left
    apply Round.cover_balanced hc
    simpa only [facts,profile,Profile.balanced,Balanced] using h₁
  by_cases h₂ : CubicBound C₀ R
  · exact Or.inl (Round.cover_cubic hc (C₀.cubic_profile R h₂))
  by_cases h₃ : SecondBound C₀
  · left
    apply Round.cover_second hc
    simpa only [facts,profile,Profile.second,SecondBound] using h₃
  have ht := ((((C₀.limits R hs).resolve_left h₀).resolve_left h₁).resolve_left h₂).resolve_left h₃
  right
  refine ⟨⟨h₀,h₁,h₂,h₃⟩, Round.cover_thirdBound hc ?_⟩
  simpa only [facts,profile,Profile.thirdBound,ThirdBound] using ht
theorem approved : Adjust.Approved h E := by
  intro C hs R
  rcases C.pick R hs with ⟨p,hp,hb,hr⟩ | ⟨he,p,hp,hb,hr⟩
  · exact ⟨_,_,_,_,_,_,_,C.valid R hs (by simp [hb]) hp hr⟩
  · exact ⟨_,_,_,_,_,_,_,C.valid R hs (fun _ => he) hp hr⟩
end Fixed
end Shared
end Axis
end Pressure
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {H : Law} {b : ℕ}
theorem Input.wide_quartic (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hn : Irreducible H) (hx : jetDegree H ≤ 4) (hv : degreeOf 1 H = 1)
    (ha : degreeOf 2 H ≤ 400000) (hw : 0 < degreeOf 3 H) (hb : degreeOf 3 H ≤ b)
    (hc : Counts g Γ H) : Γ.card ≤ 340000*(p*b+(degreeOf 2 H+100)) :=
  h.quartic_of_adjusted hΓ hn hx hv ha hw hb hc Pressure.Axis.Shared.Fixed.approved
theorem Input.quartic (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hn : Irreducible H) (hx : jetDegree H ≤ 4) (hv : degreeOf 1 H = 1)
    (ha : degreeOf 2 H ≤ 30000) (hw : 0 < degreeOf 3 H) (hb : degreeOf 3 H ≤ b)
    (hc : Counts g Γ H) : Γ.card ≤ 340000*(p*b+30100) :=
  (h.wide_quartic hΓ hn hx hv (ha.trans (by decide)) hw hb hc).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (by omega) _))
end Quartz71
end
end

/- AtlasQuillFour71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Quill
open Koala73.Geometry MvPolynomial Finset Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "v" => MvPolynomial.X
local notation "ι" => algebraMap (Polynomial L) BaseField
open Atlas71 Atlas71.Multi
open scoped Classical
variable {M N : Raw} {i : ℕ} {x : Fin 5 → BaseField} {y : Polynomial L}
variable {Γ Δ : Finset K} {g : Decoders} {s z : K} {h : ℕ}
open Quartz71 (Law jetDegree Counts Input)
open Still (short)
variable {G : Law} {j : Fin 4}
variable {r : I → K} {B₁ V₁ : Polynomial K} {J : Decoders} {a : ℕ}
theorem four : DivisorBox.Four := by
  intro r g Γ Δ B₁ V₁ J a s G q pp hs hn hx hv ha hb hc
  obtain ⟨h,hh,pk⟩ := pp
  by_cases hl : degreeOf 1 G = 0
  · have hh := scalar q hs hn ((Quartz71.degree0_jetDegree G).trans hx) hl ha hb hc
    omega
  obtain ⟨H,⟨W,rfl⟩,hi,hv'⟩ := capture (show degreeOf 1 G = 1 by omega)
  have hw := right_ne_zero_of_mul hn
  have he : jetDegree (H*W) = jetDegree H + jetDegree W :=
    weightedTotalDegree_mul _ H W hi.ne_zero hw
  rw [he] at hx
  rw [degreeOf_mul_eq hi.ne_zero hw] at hv ha hb
  let A := Δ.filter (fun z => eval (Quartz71.point g z) W = 0)
  let U := Δ.filter (fun z => ¬ eval (Quartz71.point g z) W = 0)
  have hA : A.card ≤ 296000000000 :=
    scalar q ((filter_subset ..).trans hs) hw ((Quartz71.degree0_jetDegree W).trans (by omega))
      (by omega) (by omega) (by omega) (fun _ hz => (mem_filter.mp hz).2)
  have hc' : Counts g U H := by
    intro z hz
    have hh := hc z (mem_filter.mp hz).1
    rw [map_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_right (mem_filter.mp hz).2
  have hU : U.card ≤ 3622220000000000 := by
    have hsub : U ⊆ Γ := (filter_subset ..).trans hs
    by_cases hg : degreeOf 3 H = 0
    · exact (active q pk hh hsub ((Quartz71.degree0_jetDegree H).trans (by omega))
        hv' (by omega) hg hc').trans (by decide)
    exact (q.quartic hsub hi (by omega) hv' (by omega) (Nat.pos_of_ne_zero hg)
      (b:=5) (by omega) hc').trans (by decide)
  have hT (hh' : degreeOf 3 (H*W) ≤ 4) : U.card ≤ 2898500000000000 := by
    rw [degreeOf_mul_eq hi.ne_zero hw] at hh'
    have hsub : U ⊆ Γ := (filter_subset ..).trans hs
    by_cases hg : degreeOf 3 H = 0
    · exact (active q pk hh hsub ((Quartz71.degree0_jetDegree H).trans (by omega))
        hv' (by omega) hg hc').trans (by decide)
    exact (q.quartic hsub hi (by omega) hv' (by omega) (Nat.pos_of_ne_zero hg)
      (b:=4) (by omega) hc').trans (by decide)
  have hsum : A.card + U.card = Δ.card := card_filter_add_card_filter_not _
  exact ⟨by omega,fun h' => by have := hT h';omega⟩
theorem slender : DivisorBox.Slender := DivisorBox.slender four
end Iris71.Geo.Quill
end
end
