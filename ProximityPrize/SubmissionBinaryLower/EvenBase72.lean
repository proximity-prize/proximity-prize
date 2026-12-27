import ProximityPrize.SubmissionBinaryLower.TZH4New66
import ProximityPrize.SubmissionBinaryLower.Root67
import ProximityPrize.SubmissionBinaryLower.PayD53
set_option Elab.async false

set_option linter.all false
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
def EvenSlot72 (active:Bool) (i b v k r e w a g c D:ℤ) : Prop :=
 AstraLog6430.EvenSite47 16 i b v k r e w a g c ∧
 0≤g ∧ c=g-16*((g/16)%2) ∧
 (if active then ∃ z u n:ℤ, T60.EFrame false 4 3 i b v k r e w g a z u n D else 16 ∣ k-r+w)

theorem evSplit73 {d t:ℤ} (div:d∣t) (hd:0<d) (n:ℤ):t≤d*n∨d*(n+1)≤t:=by
 obtain ⟨w,rfl⟩:=div
 rcases le_or_gt w n with h|h
 ·exact .inl (mul_le_mul_of_nonneg_left h hd.le)
 exact .inr (mul_le_mul_of_nonneg_left (by omega) hd.le)
theorem evStep73 (x n:ℤ):x≤n∨n+1≤x:=by omega
variable {i b v k r e w a g c D:ℤ}
theorem even_square72 (h:EvenSlot72 false i b v k r e w a g c D):
  84205*v-202568*i+(113359)*b≤16375*k+54000*r-44250*w-25000*e+18125*c:=by
  obtain ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h
  have re0:e≤r:=by clear * - rn er eu;omega
  have erd:2∣r-e:=Int.dvd_of_emod_eq_zero er
  have ng:g≤c+16:=by clear * - hc;omega
  have cd:32∣c:=by clear * - gd hc;omega
  have ax:a-1≤a-a%2:=by omega
  have ay:0≤a-a%2:=by clear * - an;omega
  have hd:2∣a-a%2:=by omega
  have vc0:v=0∨v=1:=by clear * - ii iv vn;omega
  have h16:16∣k-r+w:=fr
  have vc:v=0∨v=1∧a=1:=vc0.imp_right fun hv=>⟨hv,av hv⟩
  rcases cs with hw|⟨we,wu,wp,hg⟩
  ·rcases vc with nv0|⟨hv,va⟩
   ·rcases evStep73 (k) (0) with p1|p1
    ·linarith only[bi,cn,ii,p1,re0,rn,so,vn]
    ·linarith only[bi,cn,eu,hw,ii,nv0,p1,re0]
   ·rcases evSplit73 h16 (by decide) (0) with p1|p1
    ·rcases evStep73 (w-r) (-2) with p2|p2
     ·linarith only[bi,cn,hv,ii,p1,p2,re0,so]
     ·linarith only[bn,hv,iv,p1,p2,rn,so]
    ·linarith only[bi,cn,eu,hv,hw,ii,p1,re0]
  rcases hg with g16|⟨ge,gr⟩
  ·rcases evSplit73 h16 (by decide) (1) with p0|p0
   ·rcases evStep73 (w-r) (6) with p1|p1
    ·rcases vc with nv0|⟨hv,va⟩
     ·rcases evStep73 (k) (9) with p3|p3
      ·linarith only[an,bi,cn,eu,g16,p1,p3,so,vn,we]
      ·linarith only[an,bi,cn,eu,g16,ii,nv0,p0,p3,we]
     ·linarith only[bi,cn,eu,g16,hv,ii,p0,so,va,we]
    ·linarith only[an,bi,cn,eu,g16,p0,p1,so,vn,we]
   ·rcases vc with nv0|⟨hv,va⟩
    ·rcases evStep73 (w-r) (10) with p2|p2
     ·linarith only[an,bi,cn,eu,g16,ii,nv0,p0,p2,we]
     ·rcases evSplit73 erd (by decide) (5) with p3|p3
      ·rcases evStep73 (r) (10) with p4|p4
       ·linarith only[an,g16,iv,p4,vn,we,wu]
       ·rcases evStep73 (i) (0) with p5|p5
        ·linarith only[g16,p2,p3,p4,p5,wp]
        ·rcases evStep73 (w-r) (11) with p6|p6
         ·linarith only[bi,cn,eu,nv0,p0,p4,p5,p6]
         ·linarith only[g16,iv,p3,p4,p6,vn,wp]
      ·rcases evStep73 (i) (0) with p4|p4
       ·linarith only[en,g16,p2,p3,p4,wp]
       ·linarith only[bi,cn,en,g16,nv0,p0,p3,p4,wp]
    ·linarith only[bi,cn,eu,g16,hv,ii,p0,va,we,wu]
  ·rcases evSplit73 h16 (by decide) (2) with p0|p0
   ·linarith only[an,bi,eu,ge,gr,ii,p0,so,vn,we]
   ·rcases evSplit73 erd (by decide) (11) with p1|p1
    ·linarith only[bi,eu,gr,ii,p0,p1,vn,wp,wu]
    ·rcases evSplit73 gd (by decide) (2) with p2|p2
     ·linarith only[bi,eu,gr,ii,p1,p2,so,wp,wu]
     ·rcases evSplit73 erd (by decide) (15) with p3|p3
      ·linarith only[an,bi,eu,ng,p2,p3,so,vn,we,wu]
      ·rcases evSplit73 h16 (by decide) (4) with p4|p4
       ·linarith only[bi,ii,ng,p2,p3,p4,so,vn,wu]
       ·linarith only[bi,eu,ii,ng,p4,so,vn,wp,wu]
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
