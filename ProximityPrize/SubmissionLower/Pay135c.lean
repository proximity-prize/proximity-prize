import ProximityPrize.SubmissionLower.Dir135
import ProximityPrize.SubmissionLower.Layer89Effective

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Layer89.Bonus135

open Finset Polynomial
open K1_14 (Shape Jet L)
open K1_14_1 (PoleData CRTLift)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 (orderOn)
open P1_7_4_1 (own_J_le_B caps_iff)
open K1_14_2_2_2_1 (jetDegree)
open Koala6978.ShaveS2Core
open Koala6978.ShaveS2Weighted
open Research6966
open PadeNativeQuotient (axis)
open Oct86
open Koala6978.Band78A1.Helper5 (helperCutoff bankAt_ok)
open Koala6978.Band78A1.HelperForbid (IsDeep)
open Koala6978.Band78A1.WideData (bankwideFree25)
open Lower6960.PrefixRows (Common)
open K1_14_2_2_2_1 (seedDegree)
open Ax Ax.Narrow126 Ax.Narrow126.Refine128 Dir
open scoped Classical
variable {P f G H : Jet} {S : Finset (Ideal Ambient)} {E:Jet} {i : Fin 2}
variable {h:ℕ} {D:PoleData h} {Crt:CRTLift D} {word:K1.I→L}


abbrev sub135 (Crt:CRTLift D) (word:K1.I→L) :=
  K1_14_1.evaluated Crt word u.shape (helperCutoff 4 h)

structure Witness (Crt:CRTLift D) (word:K1.I→L) (E:Jet) : Prop where
  com : Common (sub135 Crt word) E
  slope : E.natDegree=1
  seed : 1≤seedDegree E
  deep : IsDeep (jetDegree E) (seedDegree E)

theorem Witness.target (z:Witness Crt word E) : ∃e∈es,Above e (grade E):=by
  have sj:=z.slope
  have ue:=z.seed
  rcases z.deep with m|m|m|m|m|m
  · exact ⟨⟨2,1,33⟩,by simp [es],m.1,sj.ge,m.2⟩
  · exact ⟨⟨3,1,25⟩,by simp [es],m.1,sj.ge,m.2⟩
  · exact ⟨⟨4,1,19⟩,by simp [es],m.1,sj.ge,m.2⟩
  · exact ⟨⟨5,1,14⟩,by simp [es],m.1,sj.ge,m.2⟩
  · exact ⟨⟨6,1,9⟩,by simp [es],m.1,sj.ge,m.2⟩
  · exact ⟨⟨7,1,1⟩,by simp [es],m,sj.ge,ue⟩


theorem separate {t:Shape} {q:ℕ} (miss:∀I∈S,toJet E∉I) (pe:Prime E)
    (p:Pile S P t i q G) : IsRelPrime E G :=by
  apply pe.irreducible.isRelPrime_iff_not_dvd.mpr
  induction p with
  | one => exact fun d=>pe.not_isUnit (isUnit_of_dvd_one d)
  | @add G f _ x no ih =>
    obtain ⟨I,hi,on⟩:=x.2.2.1
    intro dv
    have d:= (pe.dvd_or_dvd dv).resolve_left ih
    exact miss I hi (I.mem_of_dvd (map_dvd toJet (pe.irreducible.dvd_symm x.1 d)) on)

theorem fit135 (wit:Witness Crt word E) (lo:2401≤h) (hi:h≤2703)
    (miss:∀I∈S,toJet E∉I) (st:Stage S P (sideBank u 68000))
    (nz:P≠0) (reserve:∀I∈S,Reserve Crt word u.shape I)
    {x : Row} (cert : Quote es u 68000 x) : Good S P (sideBank u 68000) i x := by
  obtain ⟨e,he,ge⟩ := wit.target
  obtain ⟨ps,valid,guard,fit,pq⟩ := cert
  have sq := fit.2.2.1
  have rp : 0 < x.q := by omega
  let V:=Dir.band Crt word u.shape (ceiling u.shape x.q h) (byAxis i 68000 u.side)
  have test:Pass S (sideBank u 68000) i x.q V:=by
    intro Q mem
    refine ⟨axisRowMap_caps i Q (fun j t=>?_) ((caps_iff ..).mp (Dir.reserve_caps mem) 1),
      reserve_order reserve rp sq mem⟩
    simpa [byAxis,sideBank] using KoalaRect.rectEvaluated_axis Crt word mem j t i
  have dm:0<h:=by omega
  refine ⟨rp,sq,?_⟩
  intro G dv fg

  have forced := fg.force st nz rp sq test (Dir.moving_test dm fit.2.1) dv
  have pr : Prime E := Lower6960.Prefix6969MiddleTransfer.prime_of_irred wit.com.1
  have spec:Given G Crt word u (byAxis i 68000 u.side) 81 e E:=by
    refine ⟨bankAt_ok 4 120000,lo,hi,by decide,pr.ne_zero,separate miss pr fg,ge,?_⟩
    apply Dir.forced dm fit.2.1 wit.com.1 wit.com.2.2.1
    intro Q hQ
    exact wit.com.2.2.2 _ (KoalaRect.rectEvaluated_le Crt word _ _ _ hQ)
  exact Ax.Narrow126.Refine128.charge (P:=G) (G:=G) spec pq fit (dvd_refl G) forced valid (guard e he)
theorem bound135 (wit:Witness Crt word E) (lo:2401≤h) (hi:h≤2703)
    (miss:∀I∈S,toJet E∉I) (st:Stage S P (sideBank u 68000))
    (nz:P≠0) (reserve:∀I∈S,Reserve Crt word u.shape I)

    (sx:wid P i≤19634) (sj:P.natDegree≤1013)
    (on:∀I∈S,orderOn I P 243): (∑ I∈S,axisLength i I) ≤ 2150 := by
  have first : ∀ I∈S, Ax.AllPaid S (sideBank u 68000) i P I 81:=by
    intro I hi' f ir dvd hit
    by_contra neg
    have ms:Miss S P (sideBank u 68000) i 81 f:=⟨ir,dvd,⟨I,hi',hit⟩,neg⟩
    have p:Pile S P (sideBank u 68000) i 81 (1*f):=.add .one ms (fun d=>ir.not_isUnit (isUnit_of_dvd_one d))
    rw [one_mul] at p
    have low:=ms.slope st nz (by decide) (by decide)
    have lt: f.natDegree < 1 :=((fit135 (i:=i) wit lo hi miss st nz reserve quote81).2.2 f dvd p).1
    omega
  exact Ax.Narrow126.limit (r:=81) (s:={bankwideFree25.shape with U:=19634}) nz st sx sj on 2150 123456791 xs135 first
    (fun _ hx => fit135 wit lo hi miss st nz reserve (valid135 _ hx)) (by decide +kernel) (by decide) (by decide +kernel)
end Layer89.Bonus135
end
