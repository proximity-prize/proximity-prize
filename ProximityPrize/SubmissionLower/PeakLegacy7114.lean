import ProximityPrize.SubmissionLower.PilotCash20
import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.RibbonCues3
import ProximityPrize.SubmissionLower.RibbonCues4
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 36000000
set_option maxRecDepth 43000
set_option synthInstance.maxHeartbeats 100000
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
namespace ahk.Certificate.a9e.a9c
open ahk.Dual
def n8z (b : f8P) : Prop := (b.ag9.row b.ag9.n).G ≤ 365*unit
instance (b : f8P) : Decidable (n8z b) := by unfold n8z;infer_instance
theorem n93 {k : ℕ} {l : List Bin} {i : Bin}
    (h : n8z (gaj k i))
    (next : ∀ j ∈ l, n8z (gaj k j)) :
    ∀ j ∈ i::l, n8z (gaj k j) := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl|u
  · exact h
  exact next j u
theorem oab : ∀ i ∈ f8Q.aQ9 0, n8z (gaj 0 i) :=
  fun _ h => by simp [f8Q.aQ9] at h
theorem oac : ∀ i ∈ f8Q.aQ9 1, n8z (gaj 1 i) :=
  n93 (i:=j1N) (show n8z f9X from by decide +kernel) <|
  n93 (i:=j1O) (show n8z f97 from by decide +kernel) <|
  n93 (i:=j1S) (show n8z f9F from by decide +kernel) <|
  n93 (i:=j1T) (show n8z f9O from by decide +kernel) <|
  n93 (i:=j1U) (show n8z f9Y from by decide +kernel) <|
  n93 (i:=j1V) (show n8z f98 from by decide +kernel) <|
  n93 (i:=j1W) (show n8z f9G from by decide +kernel) <|
  n93 (i:=j1X) (show n8z f9P from by decide +kernel) <|
  n93 (i:=j1Y) (show n8z f9Z from by decide +kernel) <|
  n93 (i:=j1Z) (show n8z f99 from by decide +kernel) <|
  n93 (i:=j1P) (show n8z f9H from by decide +kernel) <|
  n93 (i:=j1Q) (show n8z f9Q from by decide +kernel) <|
  n93 (i:=j1R) (show n8z f90 from by decide +kernel) <|
  (by simp)
theorem oad : ∀ i ∈ f8Q.aQ9 2, n8z (gaj 2 i) :=
  n93 (i:=j2s) (show n8z gaa from by decide +kernel) <|
  n93 (i:=j2t) (show n8z f9I from by decide +kernel) <|
  n93 (i:=j2v) (show n8z f9R from by decide +kernel) <|
  n93 (i:=j2w) (show n8z f91 from by decide +kernel) <|
  n93 (i:=j2x) (show n8z gab from by decide +kernel) <|
  n93 (i:=j2y) (show n8z f9J from by decide +kernel) <|
  n93 (i:=j2z) (show n8z f9S from by decide +kernel) <|
  n93 (i:=j2A) (show n8z f92 from by decide +kernel) <|
  n93 (i:=j2B) (show n8z gac from by decide +kernel) <|
  n93 (i:=j2C) (show n8z f9K from by decide +kernel) <|
  n93 (i:=j2u) (show n8z f9T from by decide +kernel) <|
  (by simp)
theorem oae : ∀ i ∈ f8Q.aQ9 3, n8z (gaj 3 i) :=
  n93 (i:=j21) (show n8z f93 from by decide +kernel) <|
  n93 (i:=j22) (show n8z gad from by decide +kernel) <|
  n93 (i:=j26) (show n8z f9L from by decide +kernel) <|
  n93 (i:=j27) (show n8z f9U from by decide +kernel) <|
  n93 (i:=j28) (show n8z f94 from by decide +kernel) <|
  n93 (i:=j29) (show n8z f9C from by decide +kernel) <|
  n93 (i:=j3a) (show n8z f9M from by decide +kernel) <|
  n93 (i:=j3b) (show n8z f9V from by decide +kernel) <|
  n93 (i:=j3c) (show n8z f95 from by decide +kernel) <|
  n93 (i:=j3d) (show n8z f9D from by decide +kernel) <|
  n93 (i:=j23) (show n8z f9N from by decide +kernel) <|
  n93 (i:=j24) (show n8z f9W from by decide +kernel) <|
  n93 (i:=j25) (show n8z f96 from by decide +kernel) <|
  (by simp)
theorem oaf : ∀ i ∈ f8Q.aQ9 4, n8z (gaj 4 i) :=
  n93 (i:=j3G) (show n8z f9E from by decide +kernel) <|
  (by simp [ahk.Certificate.a9e.f9B])
theorem oaa {k : ℕ} (hk : k ≤ 4) {i : Bin} (hi : i ∈ f8Q.aQ9 k) :
    n8z (gaj k i) := by
  interval_cases k
  · exact oab i hi
  · exact oac i hi
  · exact oad i hi
  · exact oae i hi
  · exact oaf i hi
end ahk.Certificate.a9e.a9c
noncomputable section
namespace ahk.Certificate.a9e.a9c.Port
set_option backward.isDefEq.respectTransparency false
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE ahk.Geo.Flow ahk.Dual ahk.Geo.ahm
open scoped Classical
variable {P : Ideal R} {F : R} {r : atH} {d : ℕ} {N : ℚ}
variable {g : a5j} {w : K} {t Γ : Finset K} {h m : ℕ} {H : Raw}
abbrev n9E : ℕ → Sea.Mode
  | 0 => oaz
  | 1 => oaA
  | 2 => oaB
  | 3 => oaC
  | _ => oaD
def finish : ℕ → ℕ
  | 0 => 1336
  | 1 => 1288
  | 2 => 1208
  | 3 => 1861
  | _ => 5588
def n8E (k : ℕ) (j : ℕ) :=
  ∃ u aOD, @Sea.verify (n9E k) (decide (k = 0)) ((n9F k).dQN.row j) u aOD (finish k) = true
theorem oax {k j : ℕ} (hk : k ≤ 4) (hj : j < (n9F k).dQN.size) : n8E k j := by
  interval_cases k
  · exact ⟨n94 j,decide (n8P j = 1),hJ9.mp oah j hj⟩
  · exact ⟨n95 j,oaH j,hJ9.mp oai j hj⟩
  · exact ⟨n96 j,oaI j,hJ9.mp oaj j hj⟩
  · exact ⟨n97 j,decide (n8Q j = 1),hJ9.mp oak j hj⟩
  · exact ⟨n98 j,decide (n8R j = 1),hJ9.mp oal j hj⟩
theorem oaw {a b A B : ℕ} (bm1 : Bool) (ha : a ≤ A) (hb : b ≤ B) :
    ahl.dQA.charge bm1 a b ≤ ahl.dQA.charge bm1 A B := by
  cases bm1 <;> unfold ahl.dQA.charge <;> split_ifs <;> omega
theorem fee {k j : ℕ} (hk : k ≤ 4) (hj : j < (n9F k).dQN.size)
    (site : @Sea.boa (n9E k) g w t (h-(n9E k).shift))
    (hi : h-(n9E k).shift ≤ finish k)
    (main : ahl.dQA.n9Z h m = decide (k = 0))
    (pr : ahl.dQA.kDA g w t h m)
    (sub : Γ ⊆ t) (hon : On g w P Γ)
    (p : baC P F 1) (v : bay P F H) (lt : dQI P)
    (cov : ((n9F k).dQN.row j).covers (bbh F) (bbi F) (bbf F) (bbg F))
    (hn : 0 ≤ N) (hu : N ≤ 265) (hc : N*aae.scale ≤ Γ.card)
    (q₄ : bbh F = 4 → bbi F = 1 → bbg F ≤ 30 →
       Γ.card ≤ 392000*(2130706433*bbg F+30100))
    (q₃ : 3 ≤ bbi F → 0 < ngn (bbh F) (bbi F) →
       Γ.card ≤ ngl (n9E k).start (bbh F) (bbi F) (bbg F)) :
    N ≤ val ((n9F k).dQN.row j).rate := by
  letI : Sea.Mode := n9E k
  obtain ⟨u,aOD,ok⟩ := oax hk hj
  obtain ⟨hx,hy,ha,ha',hb,hb'⟩ := cov
  have use (c : ((n9F k).dQN.row j).nY6 (n9E k).start (finish k)) :
      N ≤ val ((n9F k).dQN.row j).rate :=
    c site site.2.2.2.1 hi sub hon p v lt hx hy ha ha' hb hb' hn hu hc q₄ q₃
  simp only [Sea.verify,Bool.or_eq_true] at ok
  rcases ok with (ok|ok)|ok
  · exact use (Sea.nlN ok)
  · obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := of_decide_eq_true ok
    have c := pr sub (hx.trans h₁) (hy.trans h₂) (h₃.trans_le ha) (ha'.trans h₄)
      (h₅.trans_le hb) (hb'.trans h₆) hon p v lt
    rw [main] at c
    have hr := (Nat.mul_le_mul_right 10000000 (oaw (decide (k = 0)) ha' hb')).trans h₇
    apply Sea.nlM hc
    exact c.le.trans (by rw [show 100000000000000 = 10000000*10000000 by decide,← mul_assoc]
                         exact Nat.mul_le_mul_right _ hr)
  split at ok
  · exact use (Sea.Cue.nmg (Sea.nmh Sea.nlw)
      (Sea.nk7 Sea.nlw) Sea.nls ok)
  exact use (Sea.Cue.valid (Sea.nlj Sea.nlw)
    (Sea.nk7 Sea.nlw) Sea.nls ok)
open baw.avW.Mixed.dQE
theorem oaE (pk : gc8 g w t h) (hl : 1145 ≤ h) (hu : h ≤ 5588)
    (hm : m ≤ h) (lf : n8t g w t h m) :
    let k := baw.avW.Mixed.dQE.band h m
    let z := n9E k
    @Sea.boa z g w t (h-z.shift) ∧ h-z.shift ≤ finish k ∧
    ahl.dQA.n9Z h m = decide (k = 0) ∧
    (z.start = 1862 → ((n9M k:ℚ)/1000) < 1595/100) := by
  let k := baw.avW.Mixed.dQE.band h m
  let z := n9E k
  obtain ⟨clear,lf⟩ := lf
  have ht : z.shift ≤ h := z.small.trans (by omega)
  have hh := Nat.sub_add_cancel ht
  have a : z.start ≤ h-z.shift ∧ h-z.shift ≤ finish k ∧
      2*h+m ≤ 3*(h-z.shift) ∧ 3*(h-z.shift) ≤ z.tip+(h-z.shift) ∧
      47284+h ≤ z.tip+(h-z.shift)+2*m ∧
      ahl.dQA.n9Z h m = decide (k = 0) ∧ (z.start = 1862 → k = 4) := by
    have hk : k ≤ 4 := by unfold k baw.avW.Mixed.dQE.band;split_ifs <;> decide
    have hw : k = baw.avW.Mixed.dQE.band h m := rfl
    unfold z
    generalize k = n at hk hw ⊢
    unfold baw.avW.Mixed.dQE.band at hw
    unfold ahl.dQA.n9Z
    interval_cases n
    · change 1292 ≤ h-0 ∧ h-0 ≤ 1336 ∧ 2*h+m ≤ 3*(h-0) ∧
        3*(h-0) ≤ 45468+(h-0) ∧ 47284+h ≤ 45468+(h-0)+2*m ∧
        decide (h ≤ 1336 ∧ 908 ≤ m) = decide (0 = 0) ∧ (1292 = 1862 → 0 = 4)
      split_ifs at hw <;> norm_num at hw <;> norm_num <;> omega
    · change 1200 ≤ h-48 ∧ h-48 ≤ 1288 ∧ 2*h+m ≤ 3*(h-48) ∧
        3*(h-48) ≤ 45746+(h-48) ∧ 47284+h ≤ 45746+(h-48)+2*m ∧
        decide (h ≤ 1336 ∧ 908 ≤ m) = decide (1 = 0) ∧ (1200 = 1862 → 1 = 4)
      split_ifs at hw <;> norm_num at hw <;> norm_num <;> omega
    · change 1017 ≤ h-128 ∧ h-128 ≤ 1208 ∧ 2*h+m ≤ 3*(h-128) ∧
        3*(h-128) ≤ 47412+(h-128) ∧ 47284+h ≤ 47412+(h-128)+2*m ∧
        decide (h ≤ 1336 ∧ 908 ≤ m) = decide (2 = 0) ∧ (1017 = 1862 → 2 = 4)
      split_ifs at hw <;> norm_num at hw <;> norm_num <;> omega
    · change 1337 ≤ h-0 ∧ h-0 ≤ 1861 ∧ 2*h+m ≤ 3*(h-0) ∧
        3*(h-0) ≤ 47284+(h-0) ∧ 47284+h ≤ 47284+(h-0)+2*m ∧
        decide (h ≤ 1336 ∧ 908 ≤ m) = decide (3 = 0) ∧ (1337 = 1862 → 3 = 4)
      split_ifs at hw <;> norm_num at hw <;> norm_num <;> omega
    · change 1862 ≤ h-0 ∧ h-0 ≤ 5588 ∧ 2*h+m ≤ 3*(h-0) ∧
        3*(h-0) ≤ 47284+(h-0) ∧ 47284+h ≤ 47284+(h-0)+2*m ∧
        decide (h ≤ 1336 ∧ 908 ≤ m) = decide (4 = 0) ∧ (1862 = 1862 → 4 = 4)
      split_ifs at hw <;> norm_num at hw <;> norm_num <;> omega
  obtain ⟨ha,hb,hc,hd,he,hf,hg⟩ := a
  refine ⟨⟨hh.symm ▸ pk,by omega,by omega,ha,by have := z.small;omega,?_⟩,hb,hf,?_⟩
  · rw [hh]
    exact lf _ _ hc hd he
  intro hs
  change (n9M k:ℚ)/1000 < _
  rw [hg hs]
  norm_num [n9M]
end ahk.Certificate.a9e.a9c.Port
end
noncomputable section
namespace ahk.Certificate.a9e.Section
set_option backward.isDefEq.respectTransparency false
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE ahk.Geo.Flow a9c ahk.Dual ahk.Geo.ahm
section
open scoped Classical
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ} {E : ℚ} {b : f8P}
variable {g : a5j} {w : K} {t Γ : Finset K} {h : ℕ} {H : Raw}
namespace gin
variable (q : gin g w t Γ h P r)
include q
theorem oaJ (p : baC P F d) (v : bay P F H)
    (ha : bbf F ≤ 11000) (hb : 1 ≤ bbg F)
    (hp : 0 < ngn (bbh F) (bbi F)) :
    Γ.card ≤ a6I.a6H.a6L.whole (bbh F) (bbi F)
      (2130706433*bbg F+11010+2000000*bbi F) := by
  obtain ⟨G,l⟩ := Slope.h5B v.lift v.dS9 p q.cover
  obtain ⟨_,_,_,_,_,u⟩ := q.h5x
  have hs : a6I.a6H.a6L.Small (a6I.jetDegree G) (MvPolynomial.degreeOf 1 G) := by
    change a6I.a6H.a6L.Small (ghP.jetDegree G) _
    rw [l.width,l.slope]
    unfold a6I.a6H.a6L.Small
    unfold ngn at hp
    split at hp <;> omega
  have hc := a6I.a6H.a6L.direct ahk.Line.n9X u q.subset l.dZ7 hs
    (l.first.trans_le ha) hb l.second.le l.afs
  have he : a6I.jetDegree G = bbh F := l.width
  rw [he,l.slope] at hc
  exact hc
theorem oau (p : baC P F d) (v : bay P F H) (ha : bbf F ≤ 11000)
    (hb : 1 ≤ bbg F) (hx : bbh F = 4) (hy : bbi F = 1) :
    Γ.card ≤ 392000*(2130706433*bbg F+30100) := by
  obtain ⟨G,l⟩ := Slope.h5B v.lift v.dS9 p q.cover
  obtain ⟨_,_,_,_,_,u⟩ := q.h5x
  exact u.quartic q.subset l.dZ7 (l.width.trans_le hx.le) (l.slope.trans hy)
    (l.first.trans_le (ha.trans Dp)) (l.second.symm ▸ hb) l.second.le l.afs
theorem n90 (hv : dim (ggH P) = 3) (p : baC P F d) (v : bay P F H)
    (a : n8x r P E) (ha : bbf F ≤ 11000) (hb : 1 ≤ bbg F)
    (hy : bbi F = 2) : 4 ≤ bbh F := by
  by_contra! hx
  have ht := p.xy
  have hs : 0 < ngn (bbh F) (bbi F) := by
    rw [hy]
    rcases (show bbh F = 2 ∨ bbh F = 3 by omega) with H|H <;> rw [H] <;> decide
  have hc := q.oaJ p v ha hb hs
  rw [hy] at hc
  have h₀ : Γ.card ≤ 14356*(2130706433*bbg F+11010+2000000*2)+1024 := hc
  have he := q.count.trans (Nat.cast_le (α:=ℚ) |>.mpr h₀)
  have hh := q.high
  norm_num [f8Q.scale,Dual.val,Dual.unit,rat] at he hh
  obtain ⟨hg,hb',_⟩ := a.n9Q hv p
  have hf : 2 ≤ Plane.fee θ (bbh F) (bbi F) :=
    (show (2:ℚ) ≤ bbi F by exact_mod_cast hy.ge).trans (Dual.slope.gdq (by exact_mod_cast ht))
  have hf' := mul_le_mul_of_nonneg_left hf (show 0 ≤ E by linarith only [a.size])
  have hm := (Nat.cast_nonneg (α:=ℚ) (bbg F))
  have h₁ := mul_le_mul_of_nonneg_right a.size hm
  unfold Port.height n9P at hb'
  norm_num [Plane.a,θ,hDi.B] at hb'
  unfold θ at hf'
  rcases a.wide with hw|hw
  · have h₂ := mul_le_mul_of_nonneg_right hw hm
    linarith only [hh,he,hb',hf',h₂,hw,hm]
  by_cases h : 18 ≤ bbg F
  · have h₂ := hw.2.2.2 (p.front (by omega) (.inl ⟨by omega,h⟩))
    linarith only [hh,he,hb',hf',h₁,h₂,a.size]
  have h₂ : (bbg F:ℚ) < 18 := by exact_mod_cast Nat.lt_of_not_ge h
  linarith only [hh,he,hb',hf',h₁,h₂,a.size,hm]
theorem n8N (tot : 264940000000000000 = t.card) : 0 ≤ r.N ∧ r.N ≤ 265 := by
  have h₁ := (mul_nonneg (gcn _) q.degrees.2.2.1).trans q.high.le
  have h₂ := q.count.trans (Nat.cast_le (α:=ℚ) |>.mpr (Finset.card_le_card q.subset))
  rw [← tot] at h₂
  norm_num [f8Q.scale] at h₂
  exact ⟨h₁,by linarith only [h₂]⟩
end gin
theorem n8x.n8O {k : ℕ} (f : n8x r P E) (q : gin g w t Γ h P r)
    (hv : dim (ggH P) = 3) (p : baC P F d)
    (hy : 1 ≤ bbi F) (hx : bbi F = 1 → 4 ≤ bbh F) (hn : ggn P F)
    (cfg : hFE.Pass k b) (arY : gdb b.ag9.law.phase h) :
    gin.n8A b P r := by
  have hc : b.ag9.law.phase.L ≤ 72936 := cfg.1.1.trans Dp
  have hh := q.degrees.2.2.1
  rcases f.proper hv p hy hx hn q.data arY hc q.subset q.cover q.count q.high with ha|⟨hv,hb⟩
  · refine ⟨.base,trivial,by simp,.small (.front rfl ?_)⟩
    intro x h
    change r.H ≤ x at h
    have h₁ : val 8400*(r.H+35) ≤ val b.ag9.law.phase.proper*(x+35) :=
      mul_le_mul (val_le.mpr cfg.2.1) (by linarith only [h]) (by linarith only [hh]) (gcn _)
    exact ha.trans (mul_le_mul_of_nonneg_right (h₁.trans (le_max_right ..)) hh)
  have hl (x : ℚ) (h : r.H ≤ x) :
      r.N ≤ b.ag9.law.phase.gbc x*r.H := by
    exact (hb x h).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (val_le.mpr cfg.2.2.1) (sq_nonneg _)) hh)
  rcases hv with hv|hv
  · exact ⟨.full,hv,by simp,.small (.proper (.inr rfl) (fun x _ hx => hl x hx))⟩
  exact ⟨.front,hv,by simp,.small (.proper (.inl rfl) (fun x _ hx => hl x hx))⟩
theorem n8x.last {k : ℕ} (cfg : hFE.Pass k b) (last : n8w b)
    (o : hEH b r) (cap : gin.n8q b P r)
    (hk : k = 4) :
    r.H ≤ 207 ∧ r.J ≤ 207 ∧ (ahk.Geo.igA .full P → r.G ≤ 75) ∧
      (ahk.Geo.igA .front P → r.H ≤ 64) := by
  have ht := o.2.1.le.trans (val_le.mpr last.1)
  obtain ⟨hc,hg,hh⟩ := cfg.2.2.2 hk
  have u := cap .base trivial (by simp) _ le_rfl ht
  have c := (val_le.mpr hc).trans (show Dual.val (207*unit) ≤ 207 by norm_num [Dual.val,unit,rat])
  refine ⟨u.2.2.2.2.2.1.trans c,u.2.2.2.2.2.2.trans c,fun h => ?_,fun h => ?_⟩
  · exact (cap .full h (by simp) _ le_rfl ht).1.trans
      ((val_le.mpr hg).trans (by norm_num [Dual.val,unit,rat]))
  exact (cap .front h (by simp) _ le_rfl ht).2.1.trans
    ((val_le.mpr hh).trans (by norm_num [Dual.val,unit,rat]))
theorem n8x.ahw (f : n8x r P E) (hv : dim (ggH P) = 3) (p : baC P F d)
    (hy : 3 ≤ bbi F) (hs : E < 1595/100) : bbg F ≤ 120 := by
  by_contra! hb
  have hx := p.xy
  have h₀ := (f.wide.resolve_left hs.not_ge).2.2.2 (p.front (by omega) (.inl ⟨by omega,by omega⟩))
  have h₁ := (f.n9Q hv p).2.1
  have h₂ := Dual.slope.gdq (x:=(bbh F:ℚ)) (y:=bbi F) (by exact_mod_cast hx)
  have h₃ := mul_le_mul_of_nonneg_left
    ((show (3:ℚ) ≤ bbi F by exact_mod_cast hy).trans h₂) (show 0 ≤ E by linarith only [f.size])
  have h₄ := mul_le_mul_of_nonneg_left (show (120:ℚ) < bbg F by exact_mod_cast hb).le
    (show 0 ≤ E by linarith only [f.size])
  unfold Port.height n9P at h₁
  norm_num [Plane.a,θ,hDi.B] at h₁
  unfold θ at h₃
  linarith only [h₀,h₁,h₃,h₄,f.size]
end
section
open baw.avW.Mixed.dQE
open scoped Classical
variable {P : Ideal R} {F : R} {r : Entry} {i : Bin}
variable {g : a5j} {w : K} {t Γ : Finset K} {h m : ℕ} {H : Raw}
theorem gin.n9V (q : gin g w t Γ h P r) (lower20 : 1145 ≤ h)
    (f : n8x r P ((Port.n9M (baw.avW.Mixed.dQE.band h m):ℚ)/1000))
    (hk : baw.avW.Mixed.dQE.band h m ≤ 4) (hi : i ∈ f8Q.aQ9 (baw.avW.Mixed.dQE.band h m))
    (hm : m ≤ h) (tot : 264940000000000000 = t.card)
    (pr : ahl.dQA.kDA g w t h m) (lf : n8t g w t h m)
    (pay : n8D (gaj (baw.avW.Mixed.dQE.band h m) i) P r)
    (hv : dim (ggH P) = 3) (p : baC P F 1)
    (hy : 1 ≤ bbi F) (hx : bbi F = 1 → 4 ≤ bbh F) (v : bay P F H) :
    gin.n8A (gaj (baw.avW.Mixed.dQE.band h m) i) P r := by
  have lt : dQI P := f.par.asH
  obtain ⟨ha,hb⟩ := ahm.gir p v lt hy
  obtain ⟨_,ha',hb',_⟩ := f.bound hv p hy
  have hx' (ht : bbi F ≤ 2) : 4 ≤ bbh F := by
    by_cases h : bbi F = 1
    · exact hx h
    exact q.n90 hv p v f ha' hb (by omega)
  obtain ⟨hl,hu⟩ := q.n8N tot
  apply f.oaN hv p hy hx' hb pay
  apply Port.Panel.n9Y (Port.dSc hk hi) hy p.xy hx' ha ha' hb hb' hu
  intro j hj cov
  obtain ⟨site,top,main,hs⟩ := Port.oaE q.data lower20 q.span.high hm lf
  refine Port.fee hk hj site top main pr q.subset q.cover p v lt cov hl hu q.count
    (fun hl hh _ => q.oau p v ha' hb hl hh) ?_
  intro hl hf
  unfold ngl
  rw [min_eq_left (by split
                      next h => exact f.ahw hv p hl (hs h)
                      exact hb')]
  exact q.oaJ p v ha' hb hf
theorem gin.n8H (q : gin g w t Γ h P r) (lower20 : 1145 ≤ h)
    (axis : hGo P = true)
    (f : n8x r P ((Port.n9M (baw.avW.Mixed.dQE.band h m):ℚ)/1000))
    (hk : baw.avW.Mixed.dQE.band h m ≤ 4) (hi : i ∈ f8Q.aQ9 (baw.avW.Mixed.dQE.band h m))
    (hm : m ≤ h) (tot : 264940000000000000 = t.card)
    (pr : ahl.dQA.kDA g w t h m) (lf : n8t g w t h m)
    (pay : n8D (gaj (baw.avW.Mixed.dQE.band h m) i) P r)
    (arY : gdb (gaj (baw.avW.Mixed.dQE.band h m) i).ag9.law.phase h) :
    gin.n8A (gaj (baw.avW.Mixed.dQE.band h m) i) P r := by
  obtain ⟨hv,F,d,p⟩ := q.plane
  have hc := q.cuts hv p
  obtain ⟨hy,hx⟩ := hc.2.2.2.2.2.1 axis
  have hx₀ : bbh F < bb9 := by
    exact_mod_cast (hc.1.trans (mul_le_mul_of_nonneg_left q.degrees.2.1 (by norm_num))).trans_lt
      (show (4:ℚ)*2920 < bb9 by norm_num [bb9])
  rcases p.branch f.par.prime (p.xy.trans_lt hx₀) with hn|⟨H,v⟩
  · exact f.n8O q hv p hy hx hn (hFE.n9K hk hi).2 arY
  have he := p.degree_one f.par.prime f.par.size ((v.lift.fits p.free).polar p.xy hy) v.graph.law v.graph.akE
  subst d
  exact q.n9V lower20 f hk hi hm tot pr lf pay hv p hy hx v
end
end ahk.Certificate.a9e.Section
end
noncomputable section
namespace baw.avW.Mixed.dQE
set_option backward.isDefEq.respectTransparency false
open ahk.Geo ahk.Certificate
open baw.baA ahk ahk.Geo ahk.Dual
open ahk.Certificate.a9e ahk.Certificate.a9e.Section ahk.Certificate.a9e.a9c
open ahk.Certificate.a9e.Section.gin
open scoped Classical
theorem n8G : n8s := by
  intro g w t h m N rows i j s cut sel
  let C := (ak5 h m).cost h*1000
  let Δ := kR7 N C i t cut
  let aXv := oat h m s.high
  let E : ℚ := (ak5 h m).slope/1000
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=f8Q.mid by norm_num [median,f8Q.mid,value,ahk.Certificate.rat]) s.safe.2.2.1
  have keep := sel.keep ht
  have q : Regular N C i j g w t Δ cut := ⟨sel,ht,keep.sub,keep.ok⟩
  obtain ⟨hm,c,hc,ready⟩ := n8M h m s.high
  have hk : band h m ≤ 4 := by unfold baw.avW.Mixed.dQE.band;split_ifs <;> decide
  have eq : ((Port.n9M (band h m):ℚ)/1000) = E := by
    unfold E baw.avW.Mixed.dQE.ak5 baw.avW.Mixed.dQE.band
    split_ifs <;> rfl
  have he : 10751/1000 ≤ E := by
    rw [← eq]
    generalize band h m = k at hk ⊢
    interval_cases k <;> norm_num [Port.n9M]
  have hw (hn : band h m ≠ 4) : 1595/100 ≤ E := by
    rw [← eq]
    generalize band h m = k at hk hn ⊢
    interval_cases k <;> norm_num [Port.n9M]
    exact (hn rfl).elim
  have loc := s.sel.hFQ.row
  have hq := oav hk loc
  have a := dFL hk loc
  have u := ready i loc
  have cfg := (hFE.n9K hk loc).2
  have last := n9L hk loc
  intro _ _ _ P hp _ hn ho akE cap axis
  let r := nVa N C i aXv.aFk Δ cut P
  have lid := n9W last ho cap
  have dXF (hc : ahk.Geo.igA .full P) : r.G ≤ 365 := by
    have htick := ho.2.1.le.trans (val_le.mpr last.1)
    have hu := cap .full hc (by simp) _ le_rfl htick
    exact hu.1.trans ((val_le.mpr (oaa hk loc)).trans
      (by norm_num [Dual.val,Dual.unit,ahk.Certificate.rat]))
  have f : n8x r P E := by
    refine ⟨?_,he,?_,?_,?_,akE.left,akE.right,?_,dXF,lid.front,lid.back⟩
    · simpa only [axis] using akE.parent
    · simp only [r,nVa,h4y,ite_eq_right hn,axis]
      rfl
    · simp only [r,nVa,h4y,ite_eq_right hn,axis]
      change E*hDJ P = 4*hDi.B*(E*(a7k P/2+hDJ P/(4*hDi.B))-E*a7k P/2)
      norm_num [hDi.B];ring
    · simp only [r,nVa,h4y,ite_eq_right hn,axis]
      change E*ggq P = 4*hDi.A*(E*(a7k P/2+ggq P/(4*hDi.A))-E*a7k P/2)
      norm_num [hDi.A];ring
    by_cases hd : band h m = 4
    · exact .inr (n8x.last cfg last ho cap hd)
    exact .inl (hw hd)
  have pay : n8D (gaj (band h m) i) P r := by
    intro F d p hy b hx hz
    have hi := (akE.n8N s.count).1
    apply (q.batch (D:=aXv.aFk) s.sel hp).oap s.sel u.1 hc (by have := s.low; omega) s.high s.data
      ⟨hq.af6,hq.ag9,hq.stop,a.1,a.2.1,a.2.2,u.2,hq.ceX⟩ hm cfg.1 hi _ p hy hx hz
    intro J hj
    exact ((Finset.mem_filter.mp hj).2 : hFq N C i J = P) ▸ (hFo N C i J).cover
  have hjet := n9T hc
  have hjFrame := n9U hc
  obtain ⟨_,_,h₁,h₂,h₃⟩ := u.1
  exact akE.n8H s.low axis (eq.symm ▸ f) hk loc s.simple s.count s.five.1 s.five.2 pay
    ⟨by have := s.low; omega,s.high,by omega,by omega,by omega⟩
theorem j8Z : n8F := oaF n92 n8G
end baw.avW.Mixed.dQE
end
noncomputable section
namespace ahk.Certificate.a9e.a9c.Port.aAy
open ahk.Geo ahk.Geo.ahm ahk.Dual ahk.Certificate.a9e.a9c.aAy
variable {x y a k : ℕ} {N : ℚ}
theorem n8T {r : atH} {n path : ℕ}
    (h : traverse (fun j => test (ahk.Certificate.a9e.a9c.aAy.nVq j) r 14875 &&
      decide (ajR (nVv j) r ∧ n+2 ≤ (ahk.Certificate.a9e.a9c.aAy.nVq j).tick))
        16 (nVC 7) path = true)
    (hy : 1 ≤ y) (hx : y ≤ x) (he : x+2*y=n)
    (hl : 18 ≤ n) (hu : n ≤ 22)
    (ht : r.x+2*r.y=n) (hr : 6 ≤ r.x) (hq : r.y ≤ y)
    (ha : r.al ≤ a) (hb : r.bl ≤ k) (hn : N ≤ val r.rate) :
    n8u x y a k N := by
  obtain ⟨i,hp,hc⟩ := oaL h
  obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hf,hh⟩ := of_decide_eq_true hh
  have b := (test.sound hc).1
  refine ⟨7,i,by decide,by decide,hp,
    b.bld (by positivity) ?_ ?_ ha hb hn (.inr (.inr ?_)),?_⟩
  · rw [b.cls]
    have hx₀ : x ≥ 6 := by omega
    simp only [family,hr,hx₀,or_true,if_true]
  · rw [n9N,n9N]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact_mod_cast (show n99 r.x r.y ≤ n99 x y by unfold n99; omega)
  · apply le_trans _ (Nat.cast_le.mpr hh)
    rw [n9N]
    have hv : n99 x y ≤ (n+1)*28896 := by unfold n99; omega
    have hp := Nat.cast_le (α:=ℚ) |>.mpr hv
    norm_num [θ]
    push_cast at hp
    linarith only [hp]
  obtain ⟨f₁,f₂,f₃,f₄⟩ := hf
  refine ⟨fun h => (f₁ h).trans ha,?_,?_,n8r.mono f₄ (by omega) hb⟩
  · intro h
    have he := f₂ h
    exact ⟨hy,by omega⟩
  · intro h
    have he := f₃ h
    omega
theorem oay (hy : 1 ≤ y) (hx : y ≤ x)
    (ha : 1 ≤ a) (hb : 1 ≤ k) (hn : N ≤ 265)
    (hout : ¬(x+2*y ≤ 18 ∧ y ≤ 5)) (hc : nf8 x y a k N) : n8u x y a k N := by
  have hf : family x y k = Family.full := by
    unfold family
    rw [ite_eq_left (by omega : y ≥ 2 ∨ x ≥ 6)]
  by_cases ht18 : x+2*y ≤ 18
  · have he : x+2*y = 18 := by omega
    have h₀ : 18 = 18 → y = 6 := by omega
    by_cases c12 : k ≤ 12
    · have kp : k ≤ nfG 18 := by change k ≤ 46; omega
      have aKV := hc 18 he Dp Dp h₀ kp (by omega)
      have hr : N ≤ val 16843568534 := by simpa [nge,c12] using aKV
      exact n8T (n:=18) (r:=n8U) n8V hy hx he
        Dp Dp Dp Dp (show 6 ≤ y by omega)
        (show 1 ≤ a by omega) (show 1 ≤ k by omega) hr
    by_cases c24 : k ≤ 24
    · have kp : k ≤ nfG 18 := by change k ≤ 46; omega
      have aKV := hc 18 he Dp Dp h₀ kp (by omega)
      have hr : N ≤ val 19732736656 := by simpa [nge,c12,c24] using aKV
      exact n8T (n:=18) (r:=n8W) n8X hy hx he
        Dp Dp Dp Dp (show 6 ≤ y by omega)
        (show 1 ≤ a by omega) (show 13 ≤ k by omega) hr
    by_cases c32 : k ≤ 32
    · have kp : k ≤ nfG 18 := by change k ≤ 46; omega
      have aKV := hc 18 he Dp Dp h₀ kp (by omega)
      have hr : N ≤ val 22845630061 := by simpa [nge,c12,c24,c32] using aKV
      exact n8T (n:=18) (r:=n8Y) n8Z hy hx he
        Dp Dp Dp Dp (show 6 ≤ y by omega)
        (show 1 ≤ a by omega) (show 25 ≤ k by omega) hr
    by_cases c46 : k ≤ 46
    · have kp : k ≤ nfG 18 := by change k ≤ 46; omega
      have aKV := hc 18 he Dp Dp h₀ kp (by omega)
      have hr : N ≤ val 23480978125 := by simpa [nge,c12,c24,c32,c46] using aKV
      exact n8T (n:=18) (r:=n80) n81 hy hx he
        Dp Dp Dp Dp (show 6 ≤ y by omega)
        (show 1 ≤ a by omega) (show 33 ≤ k by omega) hr
    by_cases c60 : k ≤ 60
    · have hr : N ≤ val 26500000000 := hn.trans (by norm_num [ahk.Dual.val,rat,unit])
      exact n8T (n:=18) (r:=n82) n83 hy hx he
        Dp Dp Dp Dp (show 6 ≤ y by omega)
        (show 1 ≤ a by omega) (show 47 ≤ k by omega) hr
    have hr : N ≤ val 26500000000 := hn.trans (by norm_num [ahk.Dual.val,rat,unit])
    exact n8T (n:=18) (r:=n84) n85 hy hx he
      Dp Dp Dp Dp (show 6 ≤ y by omega)
      (show 1 ≤ a by omega) (show 61 ≤ k by omega) hr
  by_cases ht19 : x+2*y ≤ 19
  · have he : x+2*y = 19 := by omega
    have h₀ : 19 = 18 → y = 6 := by omega
    by_cases c6 : k ≤ 6
    · have kp : k ≤ nfG 19 := by change k ≤ 48; omega
      have aKV := hc 19 he Dp Dp h₀ kp (by omega)
      have hr : N ≤ val 15941148320 := by simpa [nge,c6] using aKV
      exact n8T (n:=19) (r:=n86) n87 hy hx he
        Dp Dp Dp Dp (show 1 ≤ y by omega)
        (show 1 ≤ a by omega) (show 1 ≤ k by omega) hr
    by_cases c15 : k ≤ 15
    · have kp : k ≤ nfG 19 := by change k ≤ 48; omega
      have aKV := hc 19 he Dp Dp h₀ kp (by omega)
      have hr : N ≤ val 18630708729 := by simpa [nge,c6,c15] using aKV
      exact n8T (n:=19) (r:=n88) n89 hy hx he
        Dp Dp Dp Dp (show 1 ≤ y by omega)
        (show 1 ≤ a by omega) (show 7 ≤ k by omega) hr
    by_cases c30 : k ≤ 30
    · have kp : k ≤ nfG 19 := by change k ≤ 48; omega
      have aKV := hc 19 he Dp Dp h₀ kp (by omega)
      have hr : N ≤ val 22995134040 := by simpa [nge,c6,c15,c30] using aKV
      exact n8T (n:=19) (r:=n9a) n9b hy hx he
        Dp Dp Dp Dp (show 1 ≤ y by omega)
        (show 1 ≤ a by omega) (show 16 ≤ k by omega) hr
    by_cases c48 : k ≤ 48
    · have kp : k ≤ nfG 19 := by change k ≤ 48; omega
      have aKV := hc 19 he Dp Dp h₀ kp (by omega)
      have hr : N ≤ val 24342933193 := by simpa [nge,c6,c15,c30,c48] using aKV
      exact n8T (n:=19) (r:=n9c) n9d hy hx he
        Dp Dp Dp Dp (show 1 ≤ y by omega)
        (show 1 ≤ a by omega) (show 31 ≤ k by omega) hr
    have hr : N ≤ val 26500000000 := hn.trans (by norm_num [ahk.Dual.val,rat,unit])
    exact n8T (n:=19) (r:=n9e) n9f hy hx he
      Dp Dp Dp Dp (show 1 ≤ y by omega)
      (show 1 ≤ a by omega) (show 49 ≤ k by omega) hr
  by_cases ht20 : x+2*y ≤ 20
  · have he : x+2*y = 20 := by omega
    have h₀ : 20 = 18 → y = 6 := by omega
    by_cases c8 : k ≤ 8
    · have kp : k ≤ nfG 20 := by change k ≤ 39; omega
      have aKV := hc 20 he Dp Dp h₀ kp (by omega)
      have hr : N ≤ val 17446158568 := by simpa [nge,c8] using aKV
      exact n8T (n:=20) (r:=n9g) n9h hy hx he
        Dp Dp Dp Dp (show 1 ≤ y by omega)
        (show 1 ≤ a by omega) (show 1 ≤ k by omega) hr
    by_cases c20 : k ≤ 20
    · have kp : k ≤ nfG 20 := by change k ≤ 39; omega
      have aKV := hc 20 he Dp Dp h₀ kp (by omega)
      have hr : N ≤ val 22888612940 := by simpa [nge,c8,c20] using aKV
      exact n8T (n:=20) (r:=n9i) n9j hy hx he
        Dp Dp Dp Dp (show 1 ≤ y by omega)
        (show 1 ≤ a by omega) (show 9 ≤ k by omega) hr
    by_cases c39 : k ≤ 39
    · have kp : k ≤ nfG 20 := by change k ≤ 39; omega
      have aKV := hc 20 he Dp Dp h₀ kp (by omega)
      have hr : N ≤ val 23738996330 := by simpa [nge,c8,c20,c39] using aKV
      exact n8T (n:=20) (r:=n9k) n9l hy hx he
        Dp Dp Dp Dp (show 1 ≤ y by omega)
        (show 1 ≤ a by omega) (show 21 ≤ k by omega) hr
    have hr : N ≤ val 26500000000 := hn.trans (by norm_num [ahk.Dual.val,rat,unit])
    exact n8T (n:=20) (r:=n9m) n9n hy hx he
      Dp Dp Dp Dp (show 1 ≤ y by omega)
      (show 1 ≤ a by omega) (show 40 ≤ k by omega) hr
  by_cases ht21 : x+2*y ≤ 21
  · have he : x+2*y = 21 := by omega
    have h₀ : 21 = 18 → y = 6 := by omega
    by_cases high : 9301 ≤ a
    · have hr : N ≤ val 26500000000 := hn.trans (by norm_num [ahk.Dual.val,rat,unit])
      exact n8T (n:=21) (r:=n9o) n9p hy hx he
        Dp Dp Dp Dp (show 1 ≤ y by omega)
        (show 9301 ≤ a by omega) (show 1 ≤ k by omega) hr
    by_cases c7 : k ≤ 7
    · have kp : k ≤ nfG 21 := by change k ≤ 16; omega
      have aKV := hc 21 he Dp Dp h₀ kp (by omega)
      have hr : N ≤ val 19987837918 := by simpa [nge,c7] using aKV
      exact n8T (n:=21) (r:=n9q) n9r hy hx he
        Dp Dp Dp Dp (show 1 ≤ y by omega)
        (show 1 ≤ a by omega) (show 1 ≤ k by omega) hr
    by_cases c16 : k ≤ 16
    · have kp : k ≤ nfG 21 := by change k ≤ 16; omega
      have aKV := hc 21 he Dp Dp h₀ kp (by omega)
      have hr : N ≤ val 23749074154 := by simpa [nge,c7,c16] using aKV
      exact n8T (n:=21) (r:=n9s) n9t hy hx he
        Dp Dp Dp Dp (show 1 ≤ y by omega)
        (show 1 ≤ a by omega) (show 8 ≤ k by omega) hr
    have hr : N ≤ val 26500000000 := hn.trans (by norm_num [ahk.Dual.val,rat,unit])
    exact n8T (n:=21) (r:=n9u) n9v hy hx he
      Dp Dp Dp Dp (show 1 ≤ y by omega)
      (show 1 ≤ a by omega) (show 17 ≤ k by omega) hr
  by_cases ht22 : x+2*y ≤ 22
  · have he : x+2*y = 22 := by omega
    have h₀ : 22 = 18 → y = 6 := by omega
    by_cases high : 9301 ≤ a
    · have hr : N ≤ val 26500000000 := hn.trans (by norm_num [ahk.Dual.val,rat,unit])
      exact n8T (n:=22) (r:=n9w) n9x hy hx he
        Dp Dp Dp Dp (show 1 ≤ y by omega)
        (show 9301 ≤ a by omega) (show 1 ≤ k by omega) hr
    by_cases c6 : k ≤ 6
    · have kp : k ≤ nfG 22 := by change k ≤ 12; omega
      have aKV := hc 22 he Dp Dp h₀ kp (by omega)
      have hr : N ≤ val 20641237595 := by simpa [nge,c6] using aKV
      exact n8T (n:=22) (r:=n9y) n9z hy hx he
        Dp Dp Dp Dp (show 1 ≤ y by omega)
        (show 1 ≤ a by omega) (show 1 ≤ k by omega) hr
    by_cases c12 : k ≤ 12
    · have kp : k ≤ nfG 22 := by change k ≤ 12; omega
      have aKV := hc 22 he Dp Dp h₀ kp (by omega)
      have hr : N ≤ val 23437744047 := by simpa [nge,c6,c12] using aKV
      exact n8T (n:=22) (r:=n9A) n9B hy hx he
        Dp Dp Dp Dp (show 1 ≤ y by omega)
        (show 1 ≤ a by omega) (show 7 ≤ k by omega) hr
    have hr : N ≤ val 26500000000 := hn.trans (by norm_num [ahk.Dual.val,rat,unit])
    exact n8T (n:=22) (r:=n9C) n9D hy hx he
      Dp Dp Dp Dp (show 1 ≤ y by omega)
      (show 1 ≤ a by omega) (show 13 ≤ k by omega) hr
  by_cases ht23 : x+2*y ≤ 23
  · obtain ⟨i,hp,hc⟩ := oaL n9G
    obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
    have b := (test.sound hc).1
    refine ⟨7,i,by decide,by decide,hp,
      b.bld (by positivity) ?_ ?_ ha hb ?_ (.inr (.inr ?_)),?_⟩
    · rw [hf]
      exact b.cls
    · change Plane.fee θ (↑(21 : ℕ)) (↑(1 : ℕ)) ≤ Plane.fee θ x y
      rw [n9N,n9N]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show n99 21 1 ≤ n99 x y by unfold n99; omega)
    · exact hn.trans (by norm_num [n8I,ahk.Dual.val,rat,unit])
    · apply le_trans _ (Nat.cast_le.mpr hh)
      rw [n9N]
      have hv : n99 x y ≤ 24*28896 := by unfold n99; omega
      have hq := Nat.cast_le (α:=ℚ) |>.mpr hv
      norm_num [θ]
      change (n99 x y:ℚ) ≤ ↑(24*28896:ℕ) at hq
      norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hq
      linarith only [hq]
    have hfloor : n8r (nVv i) x y k :=
      n8r.mono hf₀.2.2.2 (by simp only [n8I]; omega) hb
    simp [ajR,n8I] at hf₀
    simp [n8y,hf₀,hfloor]
  by_cases ht24 : x+2*y ≤ 24
  · obtain ⟨i,hp,hc⟩ := oaL n9H
    obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
    have b := (test.sound hc).1
    refine ⟨7,i,by decide,by decide,hp,
      b.bld (by positivity) ?_ ?_ ha hb ?_ (.inr (.inr ?_)),?_⟩
    · rw [hf]
      exact b.cls
    · change Plane.fee θ (↑(22 : ℕ)) (↑(1 : ℕ)) ≤ Plane.fee θ x y
      rw [n9N,n9N]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show n99 22 1 ≤ n99 x y by unfold n99; omega)
    · exact hn.trans (by norm_num [n8J,ahk.Dual.val,rat,unit])
    · apply le_trans _ (Nat.cast_le.mpr hh)
      rw [n9N]
      have hv : n99 x y ≤ 25*28896 := by unfold n99; omega
      have hq := Nat.cast_le (α:=ℚ) |>.mpr hv
      norm_num [θ]
      change (n99 x y:ℚ) ≤ ↑(25*28896:ℕ) at hq
      norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hq
      linarith only [hq]
    have hfloor : n8r (nVv i) x y k :=
      n8r.mono hf₀.2.2.2 (by simp only [n8J]; omega) hb
    simp [ajR,n8J] at hf₀
    simp [n8y,hf₀,hfloor]
  by_cases ht25 : x+2*y ≤ 25
  · obtain ⟨i,hp,hc⟩ := oaL n9I
    obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
    have b := (test.sound hc).1
    refine ⟨7,i,by decide,by decide,hp,
      b.bld (by positivity) ?_ ?_ ha hb ?_ (.inr (.inr ?_)),?_⟩
    · rw [hf]
      exact b.cls
    · change Plane.fee θ (↑(23 : ℕ)) (↑(1 : ℕ)) ≤ Plane.fee θ x y
      rw [n9N,n9N]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show n99 23 1 ≤ n99 x y by unfold n99; omega)
    · exact hn.trans (by norm_num [n8K,ahk.Dual.val,rat,unit])
    · apply le_trans _ (Nat.cast_le.mpr hh)
      rw [n9N]
      have hv : n99 x y ≤ 26*28896 := by unfold n99; omega
      have hq := Nat.cast_le (α:=ℚ) |>.mpr hv
      norm_num [θ]
      change (n99 x y:ℚ) ≤ ↑(26*28896:ℕ) at hq
      norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hq
      linarith only [hq]
    have hfloor : n8r (nVv i) x y k :=
      n8r.mono hf₀.2.2.2 (by simp only [n8K]; omega) hb
    simp [ajR,n8K] at hf₀
    simp [n8y,hf₀,hfloor]
  by_cases ht26 : x+2*y ≤ 26
  · obtain ⟨i,hp,hc⟩ := oaL n9J
    obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
    have b := (test.sound hc).1
    refine ⟨7,i,by decide,by decide,hp,
      b.bld (by positivity) ?_ ?_ ha hb ?_ (.inr (.inr ?_)),?_⟩
    · rw [hf]
      exact b.cls
    · change Plane.fee θ (↑(24 : ℕ)) (↑(1 : ℕ)) ≤ Plane.fee θ x y
      rw [n9N,n9N]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast (show n99 24 1 ≤ n99 x y by unfold n99; omega)
    · exact hn.trans (by norm_num [n8L,ahk.Dual.val,rat,unit])
    · apply le_trans _ (Nat.cast_le.mpr hh)
      rw [n9N]
      have hv : n99 x y ≤ 27*28896 := by unfold n99; omega
      have hq := Nat.cast_le (α:=ℚ) |>.mpr hv
      norm_num [θ]
      change (n99 x y:ℚ) ≤ ↑(27*28896:ℕ) at hq
      norm_num only [Nat.cast_mul,Nat.cast_ofNat] at hq
      linarith only [hq]
    have hfloor : n8r (nVv i) x y k :=
      n8r.mono hf₀.2.2.2 (by simp only [n8L]; omega) hb
    simp [ajR,n8L] at hf₀
    simp [n8y,hf₀,hfloor]
  obtain ⟨i,hp,hc⟩ := oaL aCv
  obtain ⟨hc,hh⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hf₀,hh⟩ := of_decide_eq_true hh
  have b := (test.sound hc).1
  refine ⟨7,i,by decide,by decide,hp,
    b.bld (by positivity) ?_ ?_ ha hb ?_ (.inl hh),?_⟩
  · rw [hf]
    exact b.cls
  · change Plane.fee θ (↑(25 : ℕ)) (↑(1 : ℕ)) ≤ Plane.fee θ x y
    rw [n9N,n9N]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact_mod_cast (show n99 25 1 ≤ n99 x y by unfold n99; omega)
  · exact hn.trans (by norm_num [oag,ahk.Dual.val,rat,unit])
  have hfloor : n8r (nVv i) x y k :=
    n8r.mono hf₀.2.2.2 (by simp only [oag]; omega) hb
  simp [ajR,oag] at hf₀
  simp [n8y,hf₀,hfloor]
end ahk.Certificate.a9e.a9c.Port.aAy
end
noncomputable section
namespace ahk.Certificate.a9e.Section
open baw baw.baA baw.avW abk.Geometry Finset Module
open ProximityPrize.Benchmark abk.Protocol abk.a5m abk.a5m.Orbit
open ahk.Geo ahk.Geo.baE ahk.Geo.Flow a9c ahk.Dual ahk.Geo.ahm
open scoped Classical
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ} {E : ℚ} {b : f8P}
variable {g : a5j} {w : K} {t Γ : Finset K} {h : ℕ} {H : Raw}
section
namespace gin
variable (q : gin g w t Γ h P r)
include q
theorem n91 (hv : dim (ggH P) = 3) (p : baC P F d) (v : bay P F H)
    (a : n8C r P E) (ha : bbf F ≤ 11000) (hb : 1 ≤ bbg F)
    (hy : bbi F = 2) : 4 ≤ bbh F := by
  by_contra! hx
  have ht := p.xy
  have hs : 0 < ngn (bbh F) (bbi F) := by
    rw [hy]
    rcases (show bbh F = 2 ∨ bbh F = 3 by omega) with H|H <;> rw [H] <;> decide
  have hc := q.oaJ p v ha hb hs
  rw [hy] at hc
  have h₀ : Γ.card ≤ 14356*(2130706433*bbg F+11010+2000000*2)+1024 := hc
  have he := q.count.trans (Nat.cast_le (α:=ℚ) |>.mpr h₀)
  have hh := q.high
  norm_num [f8Q.scale,Dual.val,Dual.unit,rat] at he hh
  obtain ⟨hg,hb',_⟩ := a.n9Q hv p
  have hf : 2 ≤ Plane.fee θ (bbh F) (bbi F) :=
    (show (2:ℚ) ≤ bbi F by exact_mod_cast hy.ge).trans (Dual.slope.gdq (by exact_mod_cast ht))
  have hf' := mul_le_mul_of_nonneg_left hf (show 0 ≤ E by linarith only [a.size])
  have hm := (Nat.cast_nonneg (α:=ℚ) (bbg F))
  have h₁ := mul_le_mul_of_nonneg_right a.size hm
  unfold Port.height n9P at hb'
  norm_num [Plane.a,θ,hDi.B] at hb'
  unfold θ at hf'
  have hw := a.wide
  have h₂ := mul_le_mul_of_nonneg_right hw hm
  linarith only [hh,he,hb',hf',h₂,hw,hm]
end gin
theorem n8C.n8O {k : ℕ} (f : n8C r P E) (q : gin g w t Γ h P r)
    (hv : dim (ggH P) = 3) (p : baC P F d)
    (hy : 1 ≤ bbi F) (hx : bbi F = 1 → 4 ≤ bbh F) (hn : ggn P F)
    (cfg : hFE.Pass k b) (arY : gdb b.ag9.law.phase h) :
    ∃ v, n8v v P ∧ Small b.ag9.law.phase (hEJ r v) := by
  have hc : b.ag9.law.phase.L ≤ 72936 := cfg.1.1.trans Dp
  have hh := q.degrees.2.2.1
  rcases f.proper hv p hy hx hn q.data arY hc q.subset q.cover q.count q.high with ha|⟨hv,hb⟩
  · refine ⟨.base,⟨trivial,by simp⟩,.front rfl ?_⟩
    intro x h
    change r.H ≤ x at h
    have h₁ : val 8400*(r.H+35) ≤ val b.ag9.law.phase.proper*(x+35) :=
      mul_le_mul (val_le.mpr cfg.2.1) (by linarith only [h]) (by linarith only [hh]) (gcn _)
    exact ha.trans (mul_le_mul_of_nonneg_right (h₁.trans (le_max_right ..)) hh)
  have hl (x : ℚ) (h : r.H ≤ x) :
      r.N ≤ b.ag9.law.phase.gbc x*r.H := by
    exact (hb x h).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (val_le.mpr cfg.2.2.1) (sq_nonneg _)) hh)
  rcases hv with hv|hv
  · exact ⟨.full,⟨hv,by simp⟩,.proper (.inr rfl) (fun x _ hx => hl x hx)⟩
  exact ⟨.front,⟨hv,by simp⟩,.proper (.inl rfl) (fun x _ hx => hl x hx)⟩
variable {m : ℕ}
theorem gin.oar (q : gin g w t Γ h P r)
    (f : n8C r P (14875/1000))
    (hl : 1145 ≤ h) (hu : h ≤ 1336) (hs : 801 ≤ m) (hm : m ≤ h)
    (tot : 264940000000000000 = t.card)
    (pr : ahl.dQA.nUA g w t h m) (pr6 : dRh.Uniform.dQA.nUB g w t h m)
    (lf : ∀ C τ : ℕ, 2*h+m ≤ C → C ≤ τ → 47226+h ≤ τ+2*m → baw.Lift.dQC g w t h τ C)
    (hv : dim (ggH P) = 3) (p : baC P F 1)
    (hy : 1 ≤ bbi F) (hx : bbi F = 1 → 4 ≤ bbh F) (v : bay P F H) :
    Port.aAy.n8u (bbh F) (bbi F) (bbf F) (bbg F) r.N := by
  have lt : dQI P := f.par.asH
  obtain ⟨ha,hb⟩ := ahm.gir p v lt hy
  obtain ⟨_,ha',hb',_⟩ := f.bound hv p hy
  have hx' (ht : bbi F ≤ 2) : 4 ≤ bbh F := by
    by_cases h : bbi F = 1
    · exact hx h
    exact q.n91 hv p v f ha' hb (by omega)
  obtain ⟨hn,ht⟩ := q.n8N tot
  by_cases hbr : bbh F + 2*bbi F ≤ 18 ∧ bbi F ≤ 5
  · have st : ahm.boa (bbh F) (bbi F) (bbf F) (bbg F) :=
      ⟨by have := p.xy;unfold n9O;split <;> omega,hbr.1,hy,hbr.2,ha,ha',hb,hb'⟩
    obtain ⟨j,hj,cov⟩ := Port.aAy.coverage st
    have site := Port.aAy.site q.data hl hu hs hm lf
    refine Port.aAy.oaK hj site hu (by omega) pr pr6 q.subset q.cover p v lt cov ha ha' hb hn ht q.count
      (q.oau p v ha' hb) (q.oam p v ha') (q.oan p v ha') ?_
    intro _ hf
    unfold ngl
    rw [min_eq_left (by rw [if_neg (by decide : ¬ 1145 = 1862)]; exact hb')]
    exact q.oaJ p v ha' hb hf
  exact Port.aAy.oay hy p.xy ha hb ht hbr
    (Port.aAy.nYs (Port.aAy.site q.data hl hu hs hm lf) hu
      q.subset q.cover p v lt hy ha ha' hb hn ht q.count)
end
section
open gin ahk.Certificate.Interval
theorem oaq {c : aAy.nUC} (cfg : aAy.a6E c) (ok : aAy.nUW c.ak5 = true)
    (q : gin g w t Γ h P r)
    (f : n8C r P (14875/1000))
    (hne : P ≠ ⊥) (o : hEH c.ak5 r) (meas : hEG c.ak5 r)
    (ctr : val c.core.ag9.law.tax.s*r.Q ≤ r.H) (bio : n8q c.ak5 P r)
    (pay : n8D c.ak5 P r)
    (hv : dim (ggH P) = 3) (p : baC P F 1)
    (hy : 1 ≤ bbi F) (hx : bbi F = 1 → 4 ≤ bbh F) (v : bay P F H)
    (hfloor : ((11168834:ℚ) - 5469532) / 100000000 -
      1489907 / 88024 / ((27*bbh F + 124*bbi F : ℕ) : ℚ) ≤ r.t)
    (hfloorB : ((11168834:ℚ) - 5469532) / 100000000 -
      1579715 / 88024 / ((27*bbh F + 124*bbi F + 7*bbg F : ℕ) : ℚ) ≤ r.t)
    (aTj : Port.aAy.n8u (bbh F) (bbi F) (bbf F) (bbg F) r.N)
    :
    nUz c P r := by
  obtain ⟨k,i,hk,ht,path,bid,flags⟩ := aTj
  obtain ⟨hG,hH,hJ⟩ := f.n9Q hv p
  have hb := (ahm.gir p v f.par.asH hy).2
  let fam := ahm.family (bbh F) (bbi F) (bbg F)
  have elig : n8v fam P := by
    constructor
    · unfold fam ahm.family
      split
      · exact p.full (by omega)
      split
      · exact ⟨F,1,p,hy,by omega,hb⟩
      split
      · exact p.front hy (by omega)
      trivial
    unfold fam ahm.family;split_ifs <;> simp
  have obs := n9S meas ctr bio elig
  have fee : gaX c.core.ag9.law (aAy.nVq i) (hEJ r fam) := by
    refine ⟨bid.cls.symm,bid.limit,bid.G.trans hG,bid.H.trans hH,bid.J.trans hJ,
      bid.g.trans hG,bid.h.trans hH,bid.j.trans hJ,?_⟩
    intro hz
    have u := bid.aKV.resolve_left hz
    exact pay p hy u.1 u.2
  have alert : aAy.nVk c (hEJ r fam) i := by
    constructor
    · intro h j hj ht
      exact (bio .back trivial (fun _ => p.back (flags.1 h)) j hj ht).2.2.1
    · intro h j hj ht
      exact (bio .front (p.front hy (flags.2.1 h).2) (by simp) j hj ht).2.1
    · intro _ he
      rw [cfg.direct] at he
      contradiction
    exact flags.2.2.2.valid hy ((gcn _).trans meas.start) hfloor hfloorB
  have anchor : fam = .weak → Weak.boa hEZ nUR.g P := by
    intro he
    have hxy : bbh F = 5 ∧ bbi F = 1 := by
      unfold fam ahm.family at he
      split_ifs at he <;> first | contradiction | omega
    exact Weak.boa.of_graph p v hv hxy.1 hxy.2
  have site : Weak.nUM hEZ nU2 P :=
    Weak.nUM.n9R p v hv hy (by norm_num [nU2,oaO])
  exact n8S hne o meas elig.1 anchor (z:=r.G)
    (fun _ => ⟨rfl,⟨F,1,p,p.oas (by omega)⟩,site⟩) (aAy.axis obs ok cfg hk ht path fee alert)
theorem n8C.dOm {i : Bin} (cfg : aAy.nUE i) (last : n8w (aAy.gaj i).ak5)
    (o : hEH (aAy.gaj i).ak5 r) (cap : n8q (aAy.gaj i).ak5 P r) :
    r.H ≤ 1200 ∧ r.J ≤ 1200 ∧ (ahk.Geo.igA .full P → r.G ≤ 668) := by
  have ht := o.2.1.le.trans (val_le.mpr last.1)
  obtain ⟨hc,hg⟩ := cfg
  have u := cap .base trivial (by simp) _ le_rfl ht
  have c := (val_le.mpr hc).trans (show Dual.val (1200*unit) ≤ 1200 by norm_num [Dual.val,unit,rat])
  refine ⟨u.2.2.2.2.2.1.trans c,u.2.2.2.2.2.2.trans c,fun h => ?_⟩
  have ht' := o.2.1.le.trans (val_le.mpr last.2.2.1)
  exact (cap .full h (by simp) _ last.2.1 ht').1.trans
    ((val_le.mpr hg).trans (by norm_num [Dual.val,unit,rat]))
end
end ahk.Certificate.a9e.Section
end
noncomputable section
namespace baw.avW.Mixed.dQE
open baw.baA ahk ahk.Geo ahk.Geo.ahm.ahl
open ahk.Certificate.a9e ahk.Certificate.a9e.a9c
open ahk.Certificate.a9e.Section
open abk.Protocol abk.a5m abk.a5m.Orbit
open scoped Classical
open ahk.Certificate.a9e.Section.gin
open ahk.Dual ahk.Certificate.Interval ahk.Geo.baE ahk.Geo.Flow
theorem j83 : n8B := by
  intro g w t h m u hn hl hu hs hm h5 h6 lift N tab i j s safe akt cut aTj P hp hne r o axis meas akE bio
  let C := 3*h*1000
  let Δ := kR7 N C i t cut
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=f8Q.mid by norm_num [median,f8Q.mid,value,ahk.Certificate.rat]) safe.2.2.1
  have keep := aTj.keep ht
  have q : Regular N C i j g w t Δ cut := ⟨aTj,ht,keep.sub,keep.ok⟩
  have loc := s.hFQ.row
  have aFk := aAy.nUP i loc
  have dSc := aAy.oaG i loc
  have cfg := aAy.awu i loc
  have arY := aFk.oaM (by omega) hu
  have ctr := q.control (D:=nUR) s hp hne aFk.frame.2.2.1
  have lid := n9W dSc.2 o bio
  obtain ⟨left,right,full⟩ := n8C.dOm (aAy.last i loc) dSc.2 o bio
  have f : n8C r P (14875/1000) := by
    refine ⟨?_,by norm_num,?_,?_,?_,left,right,le_rfl,full,lid.front,lid.back⟩
    · simpa only [axis] using akE.parent
    · simp only [r,nVa,h4y,ite_eq_right hne,axis]
      rfl
    · simp only [r,nVa,h4y,ite_eq_right hne,axis]
      change 14875/1000*hDJ P = 4*hDi.B*(14875/1000*(a7k P/2+hDJ P/(4*hDi.B))-14875/1000*a7k P/2)
      norm_num [hDi.B];ring
    simp only [r,nVa,h4y,ite_eq_right hne,axis]
    change 14875/1000*ggq P = 4*hDi.A*(14875/1000*(a7k P/2+ggq P/(4*hDi.A))-14875/1000*a7k P/2)
    norm_num [hDi.A];ring
  have pay : n8D (aAy.gaj i).ak5 P r := by
    intro F d p hy b hx hz
    have hi := (akE.n8N hn).1
    have high := (aAy.nUO i loc).high.symm.trans_le aFk.upper
    have srv := aAy.service (g:=g) (w:=w) (t:=t) (h:=h) u (by omega) hu s
    apply (q.batch (D:=nUR) s hp).oao s (hEk.frame aFk.frame) arY u high
      Dp srv cfg.1 hi _ p hy hx hz
    intro J hj
    exact ((Finset.mem_filter.mp hj).2 : hFq N C i J = P) ▸ (hFo N C i J).cover
  obtain ⟨hv,F,d,p⟩ := akE.plane
  have hc := akE.cuts hv p
  obtain ⟨hy,hx⟩ := hc.2.2.2.2.2.1 axis
  have hx₀ : bbh F < bb9 := by
    exact_mod_cast (hc.1.trans (mul_le_mul_of_nonneg_left akE.degrees.2.1 (by norm_num))).trans_lt
      (show (4:ℚ)*2920 < bb9 by norm_num [bb9])
  rcases p.branch f.par.prime (p.xy.trans_lt hx₀) with hn|⟨H,v⟩
  · obtain ⟨v,hv,small⟩ := f.n8O akE hv p hy hx hn cfg arY
    have hn : v ≠ .weak := by
      intro he
      subst v
      cases small with
      | front hf _ => contradiction
      | back hf _ => contradiction
      | proper hf _ => rcases hf with hf|hf <;> contradiction
    exact n8S hne o meas hv.1 (fun h => (hn h).elim) (z:=0) (fun h => (h rfl).elim)
      (aAy.small (n9S meas ctr bio hv) aFk.ok small)
  have he := p.degree_one f.par.prime f.par.size ((v.lift.fits p.free).polar p.xy hy) v.graph.law v.graph.akE
  subst d
  have hage : age N (3*h*1000) P ≤ r.t := by
    change age N (3*h*1000) P ≤ hE5 i N (3*h*1000) P
    rw [hE5,if_neg hne]
    exact le_max_right _ _
  exact oaq (aAy.nVz i loc) aFk.ok akE f hne o meas ctr bio pay hv p hy hx v
    ((ahk.Geo.ahm.Sea.baY (M:=11168834) s.hFy p f.par v hy).trans hage)
    ((ahk.Geo.ahm.Sea.ba0 (M:=11168834) s.hFy p f.par v hy).trans hage)
    (akE.oar f hl hu hs hm hn h5 h6 lift hv p hy hx v)
end baw.avW.Mixed.dQE
end
