import ProximityPrize.SubmissionBinaryLower.BetaOrders66
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407NativePlace B6407NativePlace.Jet60
set_option maxRecDepth 6500
set_option maxHeartbeats 6200000
/-- The two even orders give a residue of the cost after eliminating t.
Here u is one quarter of the Wronskian charge. Keeping the residue
modulo forty avoids enumerating the possible values of t. -/
private theorem residue67 {a H ρ τ y t u:ℤ}
    (tt:2*t=a+H+y) (sz:t%2=0) (hrz:(a+y+ρ-2*τ+t)%4=0)
    (hu:8*a+20*ρ-8*τ=4*u) :
    40 ∣ a-5*H+5*y+2*u-16*τ := by
  obtain ⟨b,hb⟩ : 2∣t := Int.dvd_of_emod_eq_zero sz
  obtain ⟨g,hg⟩ : 4∣a+y+ρ-2*τ+t := Int.dvd_of_emod_eq_zero hrz
  exact ⟨g-b, by clear * - tt hu hg hb; omega⟩

theorem c0_0 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:3≤l∧l≤4):
 91*(a%2)≤31*(8*a+20*ρ-8*τ)+167*H-15*a-152*τ+200*(if τ=8 then τ else max 0 (τ-4))+669:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt
 have mh:=s.low (by decide);obtain ⟨d,pol⟩:=s.z rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 obtain ⟨u, hu⟩ : 4 ∣ 8*a+20*ρ-8*τ := by omega
 obtain ⟨r, cut⟩ := residue67 tt sz hrz hu
 rw [hu] at d pol ⊢
 by_cases zero:τ=0
 · subst τ
   clear * - ha mh d cut pol hy
   omega
 have h:4≤τ:=by clear * - ht zero dv;omega
 have hy1:y=1:=by rw[hy,ite_eq_left (by omega:0<τ)]
 have sharp:=s.polar63 (by decide) (by omega)
 norm_num [betaWronskianConstant,betaContactConstant] at sharp
 rw [hu] at sharp
 clear * - d ha mh cut h hy1 sharp dv
 subst y
 by_cases big:τ=8∨20≤τ
 · clear cut;omega
 have times:τ=4∨τ=12∨τ=16:=by clear * - dv h big;omega
 clear big h dv
 rcases times with rfl|rfl|rfl
 · by_cases side:r≤ -2 <;> omega
 · by_cases side:r≤ -5 <;> omega
 · by_cases side:r≤ -7 <;> omega

theorem c0_1 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:3≤l∧l≤4):
 91*(a%2)≤31*(8*a+20*ρ-8*τ)+167*H-15*a-152*τ+200*(if τ=8 then τ else max 0 (τ-4))+326:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt
 have mh:=s.low (by decide);obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 obtain ⟨u, hu⟩ : 4 ∣ 8*a+20*ρ-8*τ := by omega
 obtain ⟨r, cut⟩ := residue67 tt sz hrz hu
 obtain ⟨b, hb⟩ : 2∣t := Int.dvd_of_emod_eq_zero sz
 have width : 4*b=a+H+y := by omega
 rw [hu] at d pol ⊢
 by_cases zero:τ=0
 · subst τ
   have more : -2 < u := by clear * - d pos hu; omega
   clear * - ha mh d cut pol hy more
   by_cases side:r≤ 0 <;> omega
 have h:4≤τ:=by clear * - ht zero dv;omega
 have hy1:y=1:=by rw[hy,ite_eq_left (by omega:0<τ)]
 have sharp:=s.polar63 (by decide) (by omega)
 norm_num [betaWronskianConstant,betaContactConstant] at sharp
 rw [hu] at sharp
 clear * - d ha mh cut h hy1 sharp dv width
 subst y
 by_cases big:τ=8∨20≤τ
 · clear cut width;by_cases small:a=0 <;> omega
 have times:τ=4∨τ=12∨τ=16:=by clear * - dv h big;omega
 clear big h dv
 rcases times with rfl|rfl|rfl
 · by_contra! fail
   have eq : r= -1 := by clear width;omega
   subst r
   have side : b=1 ∨ b=2 := by omega
   rcases side with rfl|rfl <;> omega
 · clear width;by_cases side:r≤ -5 <;> omega
 · clear width;by_cases side:r≤ -7 <;> omega

theorem c0_2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:3≤l∧l≤4):
 91*(a%2)+(if 1≤a then 17 else 0)≤31*(8*a+20*ρ-8*τ)+167*H-15*a-152*τ+200*(if τ=8 then τ else max 0 (τ-4)):=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt
 have mh:=s.mid (by decide);obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 obtain ⟨u, hu⟩ : 4 ∣ 8*a+20*ρ-8*τ := by omega
 obtain ⟨r, cut⟩ := residue67 tt sz hrz hu
 rw [hu] at d pol ⊢
 by_cases zero:τ=0
 · have small:4*u=0→a=0:=fun h => (pos (hu.trans h)).2 zero
   subst τ
   clear * - ha mh d cut pol hy small
   by_cases ue:u=0
   · have ae:=small (by omega);subst a;omega
   by_cases side:r≤ 0 <;> omega
 have h:4≤τ:=by clear * - ht zero dv;omega
 have hy1:y=1:=by rw[hy,ite_eq_left (by omega:0<τ)]
 have sharp:=s.polar63 (by decide) (by omega)
 norm_num [betaWronskianConstant,betaContactConstant] at sharp
 rw [hu] at sharp
 clear * - d ha mh cut h hy1 sharp dv
 subst y
 by_cases big:τ=8∨20≤τ
 · clear cut;omega
 have times:τ=4∨τ=12∨τ=16:=by clear * - dv h big;omega
 clear big h dv
 rcases times with rfl|rfl|rfl
 · by_cases side:r≤ -2 <;> omega
 · by_cases side:r≤ -5 <;> omega
 · by_cases side:r≤ -7 <;> omega

theorem c0_3 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:3≤l∧l≤4):
 91*(a%2)≤31*(8*a+20*ρ-8*τ)+167*H-15*a-152*τ+200*(if τ=8 then τ else max 0 (τ-4))-364:=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt
 have mh:=s.mid (by decide);obtain ⟨d,sim,tr⟩:=s.tri rfl
 have hy:=s.node (by decide)
 have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 obtain ⟨u, hu⟩ : 4 ∣ 8*a+20*ρ-8*τ := by omega
 obtain ⟨r, cut⟩ := residue67 tt sz hrz hu
 rw [hu] at d ⊢
 by_cases zero:τ=0
 · subst τ
   clear * - ha mh d cut sim hy
   omega
 have h:4≤τ:=by clear * - ht zero dv;omega
 have hy1:y=1:=by rw[hy,ite_eq_left (by omega:0<τ)]
 have sharp:=s.polar63 (by decide) (by omega)
 norm_num [betaWronskianConstant,betaContactConstant] at sharp
 rw [hu] at sharp
 clear * - d ha mh cut h hy1 sharp dv sim
 subst y
 by_cases big:τ=8∨20≤τ
 · clear cut;omega
 have times:τ=4∨τ=12∨τ=16:=by clear * - dv h big;omega
 clear big h dv
 rcases times with rfl|rfl|rfl
 all_goals omega

theorem c0_4 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:4∣τ) (jl:3≤l∧l≤4):
 91*(a%2)≤31*(8*a+20*ρ-8*τ)+167*H-15*a-152*τ+200*(if τ=8 then τ else max 0 (τ-4)):=by
 have ha:=s.ha;have ht:=s.ht;have tt:=s.intt
 have mh:=s.mid (by decide);obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 have f:=s.fl (by omega);have az:=f.az (by omega);have sz:=f.sz (by omega);have rz:=f.rz (by omega)
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear * - az sz rz;omega
 obtain ⟨u, hu⟩ : 4 ∣ 8*a+20*ρ-8*τ := by omega
 obtain ⟨r, cut⟩ := residue67 tt sz hrz hu
 rw [hu] at d pol ⊢
 by_cases zero:τ=0
 · have odd:=do0 zero
   rw [hu] at odd
   subst τ
   clear * - ha mh d cut odd pol yl yh yu
   by_cases side:r≤ 0 <;> omega
 have h:4≤τ:=by clear * - ht zero dv;omega
 have hy1:y=0:=yu (by omega)
 have sharp:=s.exterior66
 rw [hu] at sharp
 clear * - d ha mh cut h hy1 sharp dv
 subst y
 by_cases big:τ=8∨20≤τ
 · clear cut;omega
 have times:τ=4∨τ=12∨τ=16:=by clear * - dv h big;omega
 clear big h dv
 rcases times with rfl|rfl|rfl
 · by_contra! fail
   have eq : r= -2 := by omega
   subst r
   have ue : u=0 := by omega
   have he : H=4 := by omega
   have ae : a=4 := by omega
   subst a;omega
 · by_contra! fail
   have eq : r= -5 := by omega
   subst r
   have ue : u=0 := by omega
   have he : H=2 := by omega
   have ae : a=2 := by omega
   subst a;omega
 · by_cases side:r≤ -7 <;> omega

theorem cert0 {h:ℤ} {l:ℕ} (level:h=4) (jl:3≤l∧l≤4):
 Check65 ⟨310000,1670000,-150000,0,-1520000,2000000,0⟩ corrected65 h l:=by
 intro k a H ρ τ y t φ i m row dv
 have hi:=row.nn
 have hm:=row.mn
 have cap:=row.kind
 subst h;have dw:=dv
 have bonus65 : max 0 (τ-4) ≤ excess65 4 τ := by
  unfold excess65;split_ifs <;> omega
 interval_cases k
 ·have c:=c0_0 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤10000);simp[corrected65,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c0_1 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤10000);simp[corrected65,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c0_2 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤10000);simp[corrected65,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c0_3 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤10000);simp[corrected65,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
 ·have c:=c0_4 row dw jl;have scale:=mul_le_mul_of_nonneg_left c (by decide:(0:ℤ)≤10000);simp[corrected65,Rate.pen,Rate.node,Mix.eval];unfold excess65 at *;omega
theorem pay0 {W A R H Y₀ S U C B n0 n1 v den E i m h:ℤ} {l:ℕ}
 (b:Bounds W A R H Y₀ S U C B)
 (invoice:∀ (p:Mix) (r:Rate),Check65 p r h l→
    r.total (p.eval (8*A+20*R-8*(262144+U)) H A Y₀ (262144+U) C B) n0 n1 v den E i m)
 (level:h=4) (jl:3≤l∧l≤4) (infty:A+4*R≤W-4):
 Rate.paid corrected65 3998904 W n0 n1 v den E i m:=by
 have data:=invoice _ _ (cert0 level jl)
 obtain ⟨hm,hu,hy,he,hc,hn,hb,ha⟩:=b
 unfold Rate.paid;simp only[Rate.total,Mix.eval] at data
 linarith only[hm,hu,hy,he,hc,hn,hb,data,infty]
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
