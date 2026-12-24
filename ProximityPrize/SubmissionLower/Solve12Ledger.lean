import ProximityPrize.SubmissionLower.HeadLedger85
import ProximityPrize.SubmissionLower.Solve12Rates
import ProximityPrize.SubmissionLower.Flexible85
import ProximityPrize.SubmissionLower.Panel85
import ProximityPrize.SubmissionLower.Hybrid85_00
import ProximityPrize.SubmissionLower.Hybrid85_01
import ProximityPrize.SubmissionLower.Hybrid85_02
import ProximityPrize.SubmissionLower.Hybrid85_03
import ProximityPrize.SubmissionLower.Hybrid85_04
import ProximityPrize.SubmissionLower.Hybrid85_05
import ProximityPrize.SubmissionLower.Hybrid85_06
import ProximityPrize.SubmissionLower.Hybrid85_07
import ProximityPrize.SubmissionLower.Hybrid85_08
import ProximityPrize.SubmissionLower.Hybrid85_09

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000
namespace Koala6979.Solve12
noncomputable section
open Join03
open K1_13 (Shape InBox)
open Part41 (residual clip bank)
open Koala6978.Jet4.Subcase2bCore (shape4)
open Proof07 (dot Packing)
open Proof07.Retained (Fees85)
open Proof08 (PrefixCase short_rect projected_short Active)
open Packs

def wide85 (z:Shape):Shape:=
  let q:=box85 z 0
  ⟨max q.b ((32160*q.j + 13919)/13920),q.j,q.t⟩

abbrev combinedBudget7062:ℕ:=264000000000000000
def LeftOver (b j:ℕ):=combinedBudget7062-price b j

inductive Route (b j cap:ℕ):Prop where
  | initial (h:256600000000000000 ≤ cap)
  | panel (hj:3 ≤ j)
      (fee:∀ u v, Fees85 u v → dot v (clip (wide85 ⟨b,j,1⟩)) < 1920*u*439*(cap+1))
  | packing (hb:6 ≤ b) (hj:5 ≤ j) (hv:42 ≤ b+5*j)
      (n:ℕ) (short:n=0 ∨ Part27.prefixBound b j n < Part27.mass ∨ n ≤ 486)
      (r v:Shape) (pack:Packing r v) (ok:Available85 v)
      (bound:InBox (root85 ⟨b,j,1⟩ n) r) (hp:r.b < K1.p) (ht:r.t < K1.p)
      (fee:dot (raiseIndex v 293) (clip (box85 ⟨b,j,1⟩ n)) < 1920*293*(ord85 n)*(cap+1))
  | crossed (hj:3 ≤ j) (n l:ℕ) (tab:PrefixCase b j n l) (h:l ≤ cap)
  | exhausted (hj:3 ≤ j) (n:ℕ) (short:Part27.prefixBound b j n < Part27.mass)
      (stop:Proof07.Stop b j n)

def Settled (b j:ℕ):Prop:=
  price b j ≤ combinedBudget7062 ∧ Route b j (LeftOver b j)

private theorem wideP (b j:ℕ)
    (h: price b j ≤ combinedBudget7062 ∧ 3 ≤ j ∧
       dot vU306 (clip (wide85 ⟨b,j,1⟩)) < 1920*306*439*(LeftOver b j+1) ∧
       dot vU329 (clip (wide85 ⟨b,j,1⟩)) < 1920*329*439*(LeftOver b j+1) ∧
       dot vU339 (clip (wide85 ⟨b,j,1⟩)) < 1920*339*439*(LeftOver b j+1) ∧
       dot vU344 (clip (wide85 ⟨b,j,1⟩)) < 1920*344*439*(LeftOver b j+1) ∧
       dot vU348 (clip (wide85 ⟨b,j,1⟩)) < 1920*348*439*(LeftOver b j+1) ∧
       dot vU351 (clip (wide85 ⟨b,j,1⟩)) < 1920*351*439*(LeftOver b j+1) ∧
       dot vU353 (clip (wide85 ⟨b,j,1⟩)) < 1920*353*439*(LeftOver b j+1) ∧
       dot vU355 (clip (wide85 ⟨b,j,1⟩)) < 1920*355*439*(LeftOver b j+1) ∧
       dot vU358 (clip (wide85 ⟨b,j,1⟩)) < 1920*358*439*(LeftOver b j+1) ∧
       dot vU362 (clip (wide85 ⟨b,j,1⟩)) < 1920*362*439*(LeftOver b j+1) ∧
       dot vU366 (clip (wide85 ⟨b,j,1⟩)) < 1920*366*439*(LeftOver b j+1) ∧
       dot vU373 (clip (wide85 ⟨b,j,1⟩)) < 1920*373*439*(LeftOver b j+1) ∧
       dot vU379 (clip (wide85 ⟨b,j,1⟩)) < 1920*379*439*(LeftOver b j+1)) :
    Settled b j:=by
  refine ⟨h.1,Route.panel h.2.1 ?_⟩
  intro u v fees
  rcases fees with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem wideA (b j n:ℕ) {r v:Shape}
    (pack:Packing r v) (short:n=0 ∨ Part27.prefixBound b j n < Part27.mass ∨ n ≤ 486)
    (h:price b j ≤ combinedBudget7062 ∧ 6 ≤ b ∧ 5 ≤ j ∧ 42 ≤ b+5*j ∧
       Available85 v ∧ InBox (root85 ⟨b,j,1⟩ n) r ∧ r.b < K1.p ∧ r.t < K1.p ∧
       dot (raiseIndex v 293) (clip (box85 ⟨b,j,1⟩ n)) < 1920*293*(ord85 n)*(LeftOver b j+1)) :
    Settled b j:=by
  obtain ⟨h,hb,hj,hv,ok,bound,hp,ht,fee⟩:=h
  exact ⟨h,Route.packing hb hj hv n short r v pack ok bound hp ht fee⟩

private theorem crossed {b j n l:ℕ} (p:PrefixCase b j n l)
    (h:price b j ≤ combinedBudget7062 ∧ 3 ≤ j ∧ l ≤ LeftOver b j) :
    Settled b j:=⟨h.1,Route.crossed h.2.1 n l p h.2.2⟩

private theorem exhausted (b j:ℕ) (h:price b j ≤ combinedBudget7062 ∧ 3 ≤ j ∧
    ∃ n,Part27.prefixBound b j n < Part27.mass ∧ Proof07.Stop b j n) :
    Settled b j:=by
  obtain ⟨h,hj,n,s,e⟩:=h
  exact ⟨h,Route.exhausted hj n s e⟩

private theorem bill3 {b:ℕ} (h₁:3 ≤ 3*b) (h₂:b ≤ lastB 3):Settled b 3:=by
  have lo : 1 ≤ b:=by omega
  have hi : b ≤ 40:=h₂
  interval_cases b
  · exact wideP 1 3 (by decide)
  · exact wideP 2 3 (by decide)
  · exact wideP 3 3 (by decide)
  · exact wideP 4 3 (by decide)
  · exact wideP 5 3 (by decide)
  · exact wideP 6 3 (by decide)
  · exact wideP 7 3 (by decide)
  · exact wideP 8 3 (by decide)
  · exact wideP 9 3 (by decide)
  · exact wideP 10 3 (by decide)
  · exact wideP 11 3 (by decide)
  · exact wideP 12 3 (by decide)
  · exact wideP 13 3 (by decide)
  · exact wideP 14 3 (by decide)
  · exact wideP 15 3 (by decide)
  · exact wideP 16 3 (by decide)
  · exact wideP 17 3 (by decide)
  · exact wideP 18 3 (by decide)
  · exact wideP 19 3 (by decide)
  · exact wideP 20 3 (by decide)
  · exact wideP 21 3 (by decide)
  · exact wideP 22 3 (by decide)
  · exact wideP 23 3 (by decide)
  · exact wideP 24 3 (by decide)
  · exact wideP 25 3 (by decide)
  · exact wideP 26 3 (by decide)
  · exact wideP 27 3 (by decide)
  · exact wideP 28 3 (by decide)
  · exact wideP 29 3 (by decide)
  · exact wideP 30 3 (by decide)
  · exact wideP 31 3 (by decide)
  · exact wideP 32 3 (by decide)
  · exact wideP 33 3 (by decide)
  · exact wideP 34 3 (by decide)
  · exact wideP 35 3 (by decide)
  · exact wideP 36 3 (by decide)
  · exact wideP 37 3 (by decide)
  · exact wideP 38 3 (by decide)
  · exact wideP 39 3 (by decide)
  · exact wideP 40 3 (by decide)

private theorem bill4 {b:ℕ} (h₁:4 ≤ 3*b) (h₂:b ≤ lastB 4):Settled b 4:=by
  have lo : 2 ≤ b:=by omega
  have hi : b ≤ 38:=h₂
  interval_cases b
  · exact wideP 2 4 (by decide)
  · exact wideP 3 4 (by decide)
  · exact wideP 4 4 (by decide)
  · exact wideP 5 4 (by decide)
  · exact wideP 6 4 (by decide)
  · exact wideP 7 4 (by decide)
  · exact wideP 8 4 (by decide)
  · exact wideP 9 4 (by decide)
  · exact wideP 10 4 (by decide)
  · exact wideP 11 4 (by decide)
  · exact wideP 12 4 (by decide)
  · exact wideP 13 4 (by decide)
  · exact wideP 14 4 (by decide)
  · exact wideP 15 4 (by decide)
  · exact wideP 16 4 (by decide)
  · exact wideP 17 4 (by decide)
  · exact wideP 18 4 (by decide)
  · exact wideP 19 4 (by decide)
  · exact wideP 20 4 (by decide)
  · exact wideP 21 4 (by decide)
  · exact wideP 22 4 (by decide)
  · exact wideP 23 4 (by decide)
  · exact wideP 24 4 (by decide)
  · exact wideP 25 4 (by decide)
  · exact wideP 26 4 (by decide)
  · exact wideP 27 4 (by decide)
  · exact wideP 28 4 (by decide)
  · exact wideP 29 4 (by decide)
  · exact wideP 30 4 (by decide)
  · exact wideP 31 4 (by decide)
  · exact wideP 32 4 (by decide)
  · exact wideP 33 4 (by decide)
  · exact wideP 34 4 (by decide)
  · exact wideP 35 4 (by decide)
  · exact wideP 36 4 (by decide)
  · exact wideP 37 4 (by decide)
  · exact wideP 38 4 (by decide)

private theorem bill5 {b:ℕ} (h₁:5 ≤ 3*b) (h₂:b ≤ lastB 5):Settled b 5:=by
  have lo : 2 ≤ b:=by omega
  have hi : b ≤ 36:=h₂
  interval_cases b
  · exact wideP 2 5 (by decide)
  · exact wideP 3 5 (by decide)
  · exact wideP 4 5 (by decide)
  · exact wideP 5 5 (by decide)
  · exact wideP 6 5 (by decide)
  · exact wideP 7 5 (by decide)
  · exact wideP 8 5 (by decide)
  · exact wideP 9 5 (by decide)
  · exact wideP 10 5 (by decide)
  · exact wideP 11 5 (by decide)
  · exact wideP 12 5 (by decide)
  · exact wideP 13 5 (by decide)
  · exact wideP 14 5 (by decide)
  · exact wideP 15 5 (by decide)
  · exact wideP 16 5 (by decide)
  · exact wideP 17 5 (by decide)
  · exact wideP 18 5 (by decide)
  · exact wideP 19 5 (by decide)
  · exact wideP 20 5 (by decide)
  · exact wideP 21 5 (by decide)
  · exact wideA 22 5 486 packA00 (Or.inr (Or.inr (by decide)))
      (by unfold Available85 InBox; decide)
  · exact wideP 23 5 (by decide)
  · exact wideA 24 5 448 packA02 (Or.inr (Or.inl (projected_short 448 448 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 25 5 456 packA02 (Or.inr (Or.inl (projected_short 456 456 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 26 5 464 packA02 (Or.inr (Or.inl (projected_short 464 464 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 27 5 474 packA02 (Or.inr (Or.inl (projected_short 474 474 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 28 5 484 packA00 (Or.inr (Or.inl (projected_short 484 484 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 29 5 495 packA00 (Or.inr (Or.inl (projected_short 495 495 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 30 5 509 packA00 (Or.inr (Or.inl (projected_short 509 509 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 31 5 524 packA00 (Or.inr (Or.inl (projected_short 524 524 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 32 5 541 packA00 (Or.inr (Or.inl (projected_short 541 541 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 33 5 563 packA00 (Or.inr (Or.inl (projected_short 563 563 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 34 5 590 packA00 (Or.inr (Or.inl (projected_short 590 590 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 35 5 629 packA00 (Or.inr (Or.inl (projected_short 608 608 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 36 5 672 packA00 (Or.inr (Or.inl (projected_short 588 588 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)

private theorem bill6 {b:ℕ} (h₁:6 ≤ 3*b) (h₂:b ≤ lastB 6):Settled b 6:=by
  have lo : 2 ≤ b:=by omega
  have hi : b ≤ 34:=h₂
  interval_cases b
  · exact wideP 2 6 (by decide)
  · exact wideP 3 6 (by decide)
  · exact wideP 4 6 (by decide)
  · exact wideP 5 6 (by decide)
  · exact wideP 6 6 (by decide)
  · exact wideP 7 6 (by decide)
  · exact wideP 8 6 (by decide)
  · exact wideP 9 6 (by decide)
  · exact wideP 10 6 (by decide)
  · exact wideP 11 6 (by decide)
  · exact wideP 12 6 (by decide)
  · exact wideA 13 6 486 packA00 (Or.inr (Or.inr (by decide)))
      (by unfold Available85 InBox; decide)
  · exact wideA 14 6 486 packA00 (Or.inr (Or.inr (by decide)))
      (by unfold Available85 InBox; decide)
  · exact wideA 15 6 0 packA02 (Or.inl rfl)
      (by unfold Available85 InBox; decide)
  · exact wideA 16 6 486 packA00 (Or.inr (Or.inr (by decide)))
      (by unfold Available85 InBox; decide)
  · exact wideA 17 6 486 packA00 (Or.inr (Or.inr (by decide)))
      (by unfold Available85 InBox; decide)
  · exact wideA 18 6 0 packA02 (Or.inl rfl)
      (by unfold Available85 InBox; decide)
  · exact wideA 19 6 0 packA02 (Or.inl rfl)
      (by unfold Available85 InBox; decide)
  · exact wideA 20 6 0 packA02 (Or.inl rfl)
      (by unfold Available85 InBox; decide)
  · exact wideA 21 6 0 packA02 (Or.inl rfl)
      (by unfold Available85 InBox; decide)
  · exact wideA 22 6 467 packA00 (Or.inr (Or.inl (projected_short 467 467 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 23 6 476 packA00 (Or.inr (Or.inl (projected_short 476 476 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 24 6 485 packA00 (Or.inr (Or.inl (projected_short 485 485 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 25 6 496 packA00 (Or.inr (Or.inl (projected_short 496 496 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 26 6 507 packA00 (Or.inr (Or.inl (projected_short 507 507 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 27 6 521 packA00 (Or.inr (Or.inl (projected_short 521 521 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 28 6 535 packA00 (Or.inr (Or.inl (projected_short 535 535 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 29 6 553 packA00 (Or.inr (Or.inl (projected_short 553 553 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 30 6 573 packA00 (Or.inr (Or.inl (projected_short 573 573 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 31 6 598 packA00 (Or.inr (Or.inl (projected_short 598 598 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 32 6 632 packA00 (Or.inr (Or.inl (projected_short 632 632 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 33 6 683 packA00 (Or.inr (Or.inl (projected_short 675 675 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 34 6 750 packA00 (Or.inr (Or.inl (projected_short 651 651 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)

private theorem bill7 {b:ℕ} (h₁:7 ≤ 3*b) (h₂:b ≤ lastB 7):Settled b 7:=by
  have lo : 3 ≤ b:=by omega
  have hi : b ≤ 31:=h₂
  interval_cases b
  · exact wideP 3 7 (by decide)
  · exact wideP 4 7 (by decide)
  · exact wideP 5 7 (by decide)
  · exact wideP 6 7 (by decide)
  · exact wideP 7 7 (by decide)
  · exact wideA 8 7 486 packA00 (Or.inr (Or.inr (by decide)))
      (by unfold Available85 InBox; decide)
  · exact wideA 9 7 0 packA03 (Or.inl rfl)
      (by unfold Available85 InBox; decide)
  · exact wideA 10 7 486 packA00 (Or.inr (Or.inr (by decide)))
      (by unfold Available85 InBox; decide)
  · exact wideA 11 7 486 packA00 (Or.inr (Or.inr (by decide)))
      (by unfold Available85 InBox; decide)
  · exact wideA 12 7 0 packA03 (Or.inl rfl)
      (by unfold Available85 InBox; decide)
  · exact wideA 13 7 438 packA03 (Or.inr (Or.inl (projected_short 438 438 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 14 7 444 packA03 (Or.inr (Or.inl (projected_short 444 444 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 15 7 451 packA00 (Or.inr (Or.inl (projected_short 451 451 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 16 7 458 packA00 (Or.inr (Or.inl (projected_short 458 458 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 17 7 465 packA00 (Or.inr (Or.inl (projected_short 465 465 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 18 7 473 packA00 (Or.inr (Or.inl (projected_short 473 473 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 19 7 482 packA00 (Or.inr (Or.inl (projected_short 482 482 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 20 7 491 packA00 (Or.inr (Or.inl (projected_short 491 491 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 21 7 501 packA00 (Or.inr (Or.inl (projected_short 501 501 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 22 7 512 packA00 (Or.inr (Or.inl (projected_short 512 512 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 23 7 525 packA00 (Or.inr (Or.inl (projected_short 525 525 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 24 7 539 packA00 (Or.inr (Or.inl (projected_short 539 539 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 25 7 554 packA00 (Or.inr (Or.inl (projected_short 554 554 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 26 7 572 packA00 (Or.inr (Or.inl (projected_short 572 572 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 27 7 593 packA00 (Or.inr (Or.inl (projected_short 593 593 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 28 7 620 packA00 (Or.inr (Or.inl (projected_short 620 620 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 29 7 653 packA00 (Or.inr (Or.inl (projected_short 653 653 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 30 7 701 packA00 (Or.inr (Or.inl (projected_short 701 701 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 31 7 789 packA00 (Or.inr (Or.inl (projected_short 760 760 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)

private theorem bill8 {b:ℕ} (h₁:8 ≤ 3*b) (h₂:b ≤ lastB 8):Settled b 8:=by
  have lo : 3 ≤ b:=by omega
  have hi : b ≤ 28:=h₂
  interval_cases b
  · exact wideP 3 8 (by decide)
  · exact wideP 4 8 (by decide)
  · exact wideP 5 8 (by decide)
  · exact wideA 6 8 0 packA05 (Or.inl rfl)
      (by unfold Available85 InBox; decide)
  · exact wideA 7 8 0 packA05 (Or.inl rfl)
      (by unfold Available85 InBox; decide)
  · exact wideA 8 8 442 packA00 (Or.inr (Or.inl (projected_short 442 442 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 9 8 448 packA00 (Or.inr (Or.inl (projected_short 448 448 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 10 8 454 packA00 (Or.inr (Or.inl (projected_short 454 454 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 11 8 461 packA00 (Or.inr (Or.inl (projected_short 461 461 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 12 8 468 packA00 (Or.inr (Or.inl (projected_short 468 468 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 13 8 476 packA00 (Or.inr (Or.inl (projected_short 476 476 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 14 8 484 packA00 (Or.inr (Or.inl (projected_short 484 484 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 15 8 493 packA00 (Or.inr (Or.inl (projected_short 493 493 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 16 8 502 packA00 (Or.inr (Or.inl (projected_short 502 502 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 17 8 512 packA00 (Or.inr (Or.inl (projected_short 512 512 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 18 8 523 packA04 (Or.inr (Or.inl (projected_short 523 523 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 19 8 536 packA04 (Or.inr (Or.inl (projected_short 536 536 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 20 8 549 packA01 (Or.inr (Or.inl (projected_short 549 549 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 21 8 565 packA01 (Or.inr (Or.inl (projected_short 565 565 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 22 8 582 packA01 (Or.inr (Or.inl (projected_short 582 582 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 23 8 603 packA01 (Or.inr (Or.inl (projected_short 603 603 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 24 8 627 packA01 (Or.inr (Or.inl (projected_short 627 627 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 25 8 658 packA01 (Or.inr (Or.inl (projected_short 658 658 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 26 8 698 packA01 (Or.inr (Or.inl (projected_short 698 698 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 27 8 758 packA00 (Or.inr (Or.inl (projected_short 758 758 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 28 8 885 packA00 (Or.inr (Or.inl (projected_short 885 885 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)

private theorem bill9 {b:ℕ} (h₁:9 ≤ 3*b) (h₂:b ≤ lastB 9):Settled b 9:=by
  have lo : 3 ≤ b:=by omega
  have hi : b ≤ 24:=h₂
  interval_cases b
  · exact wideP 3 9 (by decide)
  · exact wideP 4 9 (by decide)
  · exact wideP 5 9 (by decide)
  · exact wideA 6 9 463 packA00 (Or.inr (Or.inl (short_rect (by decide) (by intros; omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 7 9 470 packA00 (Or.inr (Or.inl (short_rect (by decide) (by intros; omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 8 9 477 packA00 (Or.inr (Or.inl (short_rect (by decide) (by intros; omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 9 9 491 packA00 (Or.inr (Or.inl (projected_short 491 491 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 10 9 499 packA00 (Or.inr (Or.inl (projected_short 499 499 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 11 9 509 packA00 (Or.inr (Or.inl (projected_short 509 509 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 12 9 519 packA00 (Or.inr (Or.inl (projected_short 519 519 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 13 9 530 packA01 (Or.inr (Or.inl (projected_short 530 530 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 14 9 542 packA01 (Or.inr (Or.inl (projected_short 542 542 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 15 9 555 packA07 (Or.inr (Or.inl (projected_short 555 555 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact crossed PrefixCase.row01 (by decide)
  · exact crossed PrefixCase.row02 (by decide)
  · exact crossed PrefixCase.row03 (by decide)
  · exact crossed PrefixCase.row04 (by decide)
  · exact crossed PrefixCase.row05 (by decide)
  · exact crossed PrefixCase.row06 (by decide)
  · exact crossed PrefixCase.row07 (by decide)
  · exact crossed PrefixCase.row08 (by decide)
  · exact crossed PrefixCase.row09 (by decide)

private theorem bill10 {b:ℕ} (h₁:10 ≤ 3*b) (h₂:b ≤ lastB 10):Settled b 10:=by
  have lo : 4 ≤ b:=by omega
  have hi : b ≤ 19:=h₂
  interval_cases b
  · exact wideP 4 10 (by decide)
  · exact crossed PrefixCase.row10 (by decide)
  · exact wideA 6 10 513 packA00 (Or.inr (Or.inl (short_rect (by decide) (by intros; omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 7 10 522 packA00 (Or.inr (Or.inl (short_rect (by decide) (by intros; omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 8 10 533 packA00 (Or.inr (Or.inl (short_rect (by decide) (by intros; omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 9 10 544 packA00 (Or.inr (Or.inl (short_rect (by decide) (by intros; omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 10 10 571 packA00 (Or.inr (Or.inl (projected_short 571 571 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 11 10 586 packA01 (Or.inr (Or.inl (projected_short 586 586 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 12 10 604 packA01 (Or.inr (Or.inl (projected_short 604 604 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 13 10 625 packA06 (Or.inr (Or.inl (projected_short 625 625 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact crossed PrefixCase.row11 (by decide)
  · exact crossed PrefixCase.row12 (by decide)
  · exact crossed PrefixCase.row13 (by decide)
  · exact crossed PrefixCase.row14 (by decide)
  · exact crossed PrefixCase.row15 (by decide)
  · exact exhausted 19 10 ⟨by decide,by decide,1158,Proof08.end19_10,by unfold Proof07.Stop; decide⟩

private theorem bill11 {b:ℕ} (h₁:11 ≤ 3*b) (h₂:b ≤ lastB 11):Settled b 11:=by
  have lo : 4 ≤ b:=by omega
  have hi : b ≤ 13:=h₂
  interval_cases b
  · exact wideP 4 11 (by decide)
  · exact crossed PrefixCase.row16 (by decide)
  · exact wideA 6 11 597 packA00 (Or.inr (Or.inl (short_rect (by decide) (by intros; omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 7 11 615 packA00 (Or.inr (Or.inl (short_rect (by decide) (by intros; omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 8 11 636 packA00 (Or.inr (Or.inl (short_rect (by decide) (by intros; omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 9 11 660 packA00 (Or.inr (Or.inl (short_rect (by decide) (by intros; omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 10 11 690 packA01 (Or.inr (Or.inl (short_rect (by decide) (by intros; omega))))
      (by unfold Available85 InBox; decide)
  · exact wideA 11 11 831 packA00 (Or.inr (Or.inl (projected_short 831 831 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega))))
      (by unfold Available85 InBox; decide)
  · exact exhausted 12 11 ⟨by decide,by decide,1069,Proof08.end12_11,by unfold Proof07.Stop; decide⟩
  · exact exhausted 13 11 ⟨by decide,by decide,1069,Proof08.end13_11,by unfold Proof07.Stop; decide⟩

private theorem bill12 {b:ℕ} (h₁:12 ≤ 3*b) (h₂:b ≤ lastB 12):Settled b 12:=by
  have lo : 4 ≤ b:=by omega
  have hi : b ≤ 5:=h₂
  interval_cases b
  · exact wideP 4 12 (by decide)
  · exact exhausted 5 12 ⟨by decide,by decide,993,Proof08.end5_12,by unfold Proof07.Stop; decide⟩

theorem ledger {b j:ℕ} (hs:State b j):Settled b j:=by
  rcases hs with ⟨rfl,rfl⟩ | ⟨h₁,h₂,h₃,h₄⟩
  · exact ⟨by decide,Route.initial (by decide)⟩
  interval_cases j
  · exact bill3 h₃ h₄
  · exact bill4 h₃ h₄
  · exact bill5 h₃ h₄
  · exact bill6 h₃ h₄
  · exact bill7 h₃ h₄
  · exact bill8 h₃ h₄
  · exact bill9 h₃ h₄
  · exact bill10 h₃ h₄
  · exact bill11 h₃ h₄
  · exact bill12 h₃ h₄

theorem head_fee {w:Word} (H:Head w) :
    price (shape4 H.product).b (shape4 H.product).j ≤ combinedBudget7062:=
  (ledger (head_state H)).1

theorem head_route {w:Word} (H:Head w) :
    Route (shape4 H.product).b (shape4 H.product).j
      (combinedBudget7062 - price (shape4 H.product).b (shape4 H.product).j):=
  (ledger (head_state H)).2

end
end Koala6979.Solve12
