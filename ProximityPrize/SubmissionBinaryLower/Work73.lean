import ProximityPrize.SubmissionBinaryLower.StableGuard72
import ProximityPrize.SubmissionBinaryLower.Bare69
import ProximityPrize.SubmissionBinaryLower.Bill73
set_option linter.all false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430
open B6430Wall1R BetaKernel.Table

/-- The nonrecursive price estimates common to every long-line and edge case.
The work calculation below uses the bill itself so that it can include the
sixth price from the expanded table. -/
structure PriceShape72 (t n m v db dt du ix back:ℚ):Prop where
 span:15*(db+dt+ix)+10*(n+dt)+ix≤160000
 few:n≤15000
 unit:db=0→dt=0→du=0→ix=0→341668128000-1100000*t-20000*back-1433000*n-1403000*m+1346750*v≤0

private structure Base73 (x:ℕ→ℚ) (z ee db dt du ix sl back j l g:ℚ) : Prop where
 a1 : 0≤x 4
 a2 : 0≤x 5
 a3 : 0≤x 6
 a4 : 0≤x 12
 a5 : x 8≤x 1
 a6 : x 9+2≤x 1
 a7 : x 10+x 12+5≤2*x 1
 a10 : x 19≤x 18
 a11 : 2*x 17+x 15+1≤x 8+x 9
 a13 : x 8+(x 15-2*x 19)+4*(x 10+x 14-(524288+(x 18-x 19)/2))+2097176≤9*x 1
 a14 : 2*x 18+1≤x 15
 a20 : (1000000*x 1+2387812*x 4+1193814*x 5-1107063*x 6-79247*z)/1000000<(290227268289/1000000)
 a21 : 0≤back
 a24 : 0≤db
 a25 : 0≤dt
 a26 : 0≤du
 a27 : 0≤sl
 a29 : z+4*dt≤x 8
 a30 : x 8+4*ix+sl≤x 1
 a31 : x 9+2*ix+sl+2≤x 1
 a33 : 0≤ ix
 a34 : x 10+x 12+3*ix+5≤2*x 1
 a38 : x 10+5*ix+5≤2*x 1
 a40 : du≤db
 a41 : 0≤j
 a42 : j≤dt
 a43 : j≤x 5
 a44 : 0≤l
 a45 : l≤x 4
 a46 : 0≤g
 a47 : g≤db
 a48 : 1000*x 1+1280*(2*x 4+x 5)≤314511000+1210*x 6
 a49 : 1000*x 1+1268*(2*x 4+x 5)≤314895000+1186*x 6
 a52 : 1000000*x 1+2350477*x 4+1175133*x 5-1103560*x 6-85519*z<287864040764
 a54 : 1000000*x 1+2294668*x 4+1147192*x 5-1103801*x 6-96674*z<284233892416
 a66 : du+9*dt≤back
 a67 : -340868128000+1100000*x 1+20000*back+3863250*x 4+1413000*x 5-1336750*x 6-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j-8100000*l+12000000*g≤0

def Work73 (x:ℕ→ℚ) (db dt du ix back j l g:ℚ) : Prop :=
(1384613170649856 - (4398279200)*x 1 - (80038240)*back - (3046649318)*x 4 - (5673928600)*x 5 + (5315231162)*x 6 - (7225152160)*db - (1284435840)*dt + (4478317440)*du - (6403059200)*ix - (17925441118)*j - (12200000000)*l + (20840000000)*g < 0 ∨
     1284076797476992 - (4080424400)*x 1 - (87101680)*back - (2577184851)*x 4 - (2789394400)*x 5 + (4978354149)*x 6 - (7862777960)*db - (2103794880)*dt + (4167526080)*du - (6968134400)*ix - (19906763251)*j - (12200000000)*l + (20840000000)*g < 0 ∨
     1384613170649856 - (4398279200)*x 1 - (80038240)*back - (5478925358)*x 4 - (5673928600)*x 5 + (5315231162)*x 6 - (7225152160)*db - (1284435840)*dt + (4478317440)*du - (6403059200)*ix - (17925546518)*j - (7600000000)*l + (20840000000)*g < 0 ∨
     1200856251791488 - (3807119600)*x 1 - (93175120)*back - (2173094689)*x 4 - (3814346440)*x 5 + (4687838271)*x 6 - (8411034840)*db - (2808313920)*dt + (3900294720)*du - (7454009600)*ix - (17745870769)*j - (12200000000)*l + (20840000000)*g < 0 ∨
     1314669249190016-4178553200*x 1-84921040*back-2717975113*x 4-4976208520*x 5+5074039447*x 6-7665929200*db-1850840640*dt+4263474240*du-6793683200*ix-18059411353*j-12200000000*l+20840000000*g<0) ∧
    -1721884029350144 + (3601720800)*x 1 - (80038240)*back + (8753350682)*x 4 + (34526071400)*x 5 + (12915231162)*x 6 - (7225152160)*db - (6883288640)*dt - (3521682560)*du + (8003824000)*ix - (10525441118)*j ≤ 0

private theorem workLLNarrow70 {x:ℕ→ℚ} {z ee db dt du ix sl back j l g:ℚ}
    (base:Base73 x z ee db dt du ix sl back j l g)
    (p:LLNarrow70 x z db (2*dt+du) dt back) :
    Work73 x db dt du ix back j l g := by
 unfold Work73
 simp only [LLNarrow70,qDegree,yDegree,uDegree] at p
 obtain ⟨b0,b1,b2⟩:=p
 refine ⟨?_,?_⟩
 ·by_contra! h
  obtain ⟨bad0,bad1,bad2,bad3,bad5⟩:=h
  linarith only [base.a1,base.a2,base.a3,base.a4,base.a7,base.a10,base.a11,base.a13,base.a26,base.a27,base.a30,base.a31,base.a33,base.a40,base.a41,base.a44,base.a47,base.a66,base.a67,b0,b2,bad5]
 ·linarith only [base.a3,base.a4,base.a5,base.a7,base.a10,base.a11,base.a13,base.a24,base.a26,base.a27,base.a29,base.a30,base.a31,base.a42,base.a44,base.a45,base.a46,base.a54,base.a67,b0,b1,b2]

private theorem workLLShort70 {x:ℕ→ℚ} {z ee db dt du ix sl back j l g:ℚ}
    (base:Base73 x z ee db dt du ix sl back j l g)
    (p:(LLShort70 x db (2*dt+du) ∧ FloorLLShort70 x db (2*dt+du) back)) :
    Work73 x db dt du ix back j l g := by
 unfold Work73
 obtain ⟨p,extra⟩:=p
 unfold FloorLLShort70 at extra
 simp only [LLShort70,qDegree,yDegree,uDegree] at p
 obtain ⟨b0,b1,b2⟩:=p
 rcases extra with extra|extra
 ·exfalso;linarith only [base.a1,base.a2,base.a3,base.a5,base.a10,base.a11,base.a13,base.a24,base.a25,base.a26,base.a27,base.a31,base.a33,base.a38,base.a48,extra]
 ·refine ⟨?_,?_⟩
  ·by_contra! h
   obtain ⟨bad0,bad1,bad2,bad3,bad5⟩:=h
   linarith only [base.a3,base.a5,base.a10,base.a11,base.a13,base.a24,base.a26,base.a27,base.a29,base.a30,base.a31,base.a38,base.a45,base.a46,base.a48,base.a54,base.a67,b1,b2,extra,bad0,bad1]
  ·linarith only [base.a5,base.a10,base.a11,base.a13,base.a24,base.a26,base.a27,base.a31,base.a33,base.a38,base.a42,base.a44,base.a45,base.a46,base.a48,base.a67,b0,b1,b2,extra]

private theorem workLLArc70 {x:ℕ→ℚ} {z ee db dt du ix sl back j l g:ℚ}
    (base:Base73 x z ee db dt du ix sl back j l g)
    (p:(LLArc70 x db (2*dt+du) ∧ FloorLLArc70 x db (2*dt+du) back)) :
    Work73 x db dt du ix back j l g := by
 unfold Work73
 obtain ⟨p,extra⟩:=p
 unfold FloorLLArc70 at extra
 simp only [LLArc70,qDegree,yDegree,uDegree] at p
 obtain ⟨b0,b1,b2⟩:=p
 refine ⟨?_,?_⟩
 ·by_contra! h
  obtain ⟨bad0,bad1,bad2,bad3,bad5⟩:=h
  linarith only [base.a3,base.a4,base.a7,base.a10,base.a11,base.a13,base.a24,base.a26,base.a27,base.a29,base.a30,base.a31,base.a33,base.a44,base.a45,base.a46,base.a54,base.a67,b0,b1,b2,extra,bad1]
 ·linarith only [base.a3,base.a10,base.a11,base.a13,base.a24,base.a26,base.a27,base.a29,base.a30,base.a31,base.a33,base.a38,base.a42,base.a44,base.a45,base.a46,base.a52,base.a67,b0,b1,extra]

private theorem workLLLow70 {x:ℕ→ℚ} {z ee db dt du ix sl back j l g:ℚ}
    (base:Base73 x z ee db dt du ix sl back j l g)
    (p:(LLLow70 x db (2*dt+du) ∧ FloorLLLow70 x db (2*dt+du) back)) :
    Work73 x db dt du ix back j l g := by
 unfold Work73
 obtain ⟨p,extra⟩:=p
 unfold FloorLLLow70 at extra
 simp only [LLLow70,qDegree,yDegree,uDegree] at p
 obtain ⟨b0,b1,b2⟩:=p
 refine ⟨?_,?_⟩
 ·by_contra! h
  obtain ⟨bad0,bad1,bad2,bad3,bad5⟩:=h
  linarith only [base.a1,base.a2,base.a4,base.a6,base.a7,base.a10,base.a11,base.a13,base.a24,base.a27,base.a29,base.a30,base.a33,base.a40,base.a41,base.a44,base.a47,base.a54,base.a67,b0,b1,extra,bad5]
 ·linarith only [base.a4,base.a7,base.a10,base.a11,base.a13,base.a24,base.a26,base.a27,base.a30,base.a31,base.a34,base.a42,base.a43,base.a44,base.a45,base.a46,base.a48,base.a67,b0,b1,extra]

private theorem workLLDeep70 {x:ℕ→ℚ} {z ee db dt du ix sl back j l g:ℚ}
    (base:Base73 x z ee db dt du ix sl back j l g)
    (p:(LLDeep70 x db (2*dt+du) ∧ FloorLLDeep70 x db (2*dt+du) back)) :
    Work73 x db dt du ix back j l g := by
 unfold Work73
 obtain ⟨p,extra⟩:=p
 unfold FloorLLDeep70 at extra
 simp only [LLDeep70,qDegree,yDegree,uDegree] at p
 obtain ⟨b0,b1,b2⟩:=p
 refine ⟨?_,?_⟩
 ·by_contra! h
  obtain ⟨bad0,bad1,bad2,bad3,bad5⟩:=h
  linarith only [base.a3,base.a4,base.a6,base.a7,base.a10,base.a11,base.a13,base.a24,base.a26,base.a27,base.a29,base.a30,base.a31,base.a45,base.a46,base.a48,base.a52,base.a67,b0,b1,b2,extra,bad0]
 ·linarith only [base.a3,base.a4,base.a7,base.a10,base.a11,base.a13,base.a24,base.a26,base.a27,base.a29,base.a30,base.a31,base.a33,base.a42,base.a44,base.a45,base.a46,base.a52,base.a67,b0,b1,extra]

private theorem workLLWide70 {x:ℕ→ℚ} {z ee db dt du ix sl back j l g:ℚ}
    (base:Base73 x z ee db dt du ix sl back j l g)
    (p:(LLWide70 x db (2*dt+du) ∧ FloorLLWide70 x db (2*dt+du) back)) :
    Work73 x db dt du ix back j l g := by
 unfold Work73
 obtain ⟨p,extra⟩:=p
 unfold FloorLLWide70 at extra
 simp only [LLWide70,qDegree,yDegree,uDegree] at p
 obtain ⟨b0,b1,b2⟩:=p
 refine ⟨?_,?_⟩
 ·by_contra! h
  obtain ⟨bad0,bad1,bad2,bad3,bad5⟩:=h
  linarith only [base.a3,base.a4,base.a5,base.a7,base.a10,base.a11,base.a13,base.a24,base.a26,base.a27,base.a29,base.a30,base.a31,base.a45,base.a46,base.a48,base.a52,base.a67,b0,b1,b2,extra,bad0]
 ·linarith only [base.a4,base.a5,base.a7,base.a10,base.a11,base.a13,base.a24,base.a26,base.a27,base.a30,base.a31,base.a42,base.a44,base.a45,base.a46,base.a48,base.a67,b0,b1,b2,extra]

private theorem workLLBroad70 {x:ℕ→ℚ} {z ee db dt du ix sl back j l g:ℚ}
    (base:Base73 x z ee db dt du ix sl back j l g)
    (p:(LLBroad70 x db (2*dt+du) ∧ FloorLLBroad70 x db (2*dt+du) back)) :
    Work73 x db dt du ix back j l g := by
 unfold Work73
 obtain ⟨p,extra⟩:=p
 unfold FloorLLBroad70 at extra
 simp only [LLBroad70,qDegree,yDegree,uDegree] at p
 obtain ⟨b0,b1,b2⟩:=p
 refine ⟨?_,?_⟩
 ·by_contra! h
  obtain ⟨bad0,bad1,bad2,bad3,bad5⟩:=h
  linarith only [base.a4,base.a5,base.a7,base.a10,base.a11,base.a13,base.a24,base.a26,base.a27,base.a29,base.a30,base.a31,base.a43,base.a44,base.a45,base.a46,base.a54,base.a67,b0,b1,b2,extra,bad5]
 ·linarith only [base.a4,base.a5,base.a7,base.a10,base.a11,base.a13,base.a24,base.a26,base.a27,base.a30,base.a31,base.a42,base.a44,base.a45,base.a46,base.a48,base.a67,b0,b1,b2,extra]

private theorem workEdgeLine0 {x:ℕ→ℚ} {z ee db dt du ix sl back j l g:ℚ}
    (base:Base73 x z ee db dt du ix sl back j l g)
    (p:EdgeLine0 x db (2*dt+du)) :
    Work73 x db dt du ix back j l g := by
 unfold Work73
 simp only [EdgeLine0,qDegree,yDegree,uDegree] at p
 obtain ⟨b0,b1,boost⟩:=p
 exfalso;linarith only [base.a1,base.a4,base.a6,base.a7,base.a11,base.a14,base.a21,base.a24,base.a26,base.a27,base.a30,base.a33,base.a42,base.a43,base.a45,base.a46,base.a48,base.a49,base.a67,b0,b1]

private theorem workEdgeLine1 {x:ℕ→ℚ} {z ee db dt du ix sl back j l g:ℚ}
    (base:Base73 x z ee db dt du ix sl back j l g)
    (p:(EdgeLine1 x db (2*dt+du) ∧ FloorEdgeLine1 x db (2*dt+du) back)) :
    Work73 x db dt du ix back j l g := by
 unfold Work73
 obtain ⟨p,extra⟩:=p
 unfold FloorEdgeLine1 at extra
 simp only [EdgeLine1,qDegree,yDegree,uDegree] at p
 obtain ⟨b0,b1,b2,b3,b4,boost⟩:=p
 refine ⟨?_,?_⟩
 ·by_contra! h
  obtain ⟨bad0,bad1,bad2,bad3,bad5⟩:=h
  linarith only [base.a3,base.a4,base.a6,base.a7,base.a10,base.a11,base.a26,base.a27,base.a30,base.a33,base.a41,base.a44,base.a45,base.a46,base.a48,base.a67,b2,b3,extra,bad1,bad2]
 ·linarith only [base.a3,base.a4,base.a6,base.a7,base.a10,base.a11,base.a26,base.a27,base.a29,base.a30,base.a33,base.a42,base.a44,base.a45,base.a46,base.a48,base.a52,base.a67,b2,b4,extra]

private theorem workEdgeLine2 {x:ℕ→ℚ} {z ee db dt du ix sl back j l g:ℚ}
    (base:Base73 x z ee db dt du ix sl back j l g)
    (p:EdgeLine2 x db (2*dt+du)) :
    Work73 x db dt du ix back j l g := by
 unfold Work73
 simp only [EdgeLine2,qDegree,yDegree,uDegree] at p
 obtain ⟨b0,b1,b2⟩:=p
 refine ⟨?_,?_⟩
 ·by_contra! h
  obtain ⟨bad0,bad1,bad2,bad3,bad5⟩:=h
  linarith only [base.a4,base.a6,base.a7,base.a10,base.a11,base.a26,base.a27,base.a30,base.a33,base.a41,base.a43,base.a44,base.a45,base.a46,base.a48,base.a66,base.a67,b0,b1,b2,bad5]
 ·linarith only [base.a4,base.a6,base.a7,base.a10,base.a11,base.a24,base.a26,base.a27,base.a30,base.a33,base.a42,base.a44,base.a45,base.a46,base.a48,base.a66,base.a67,b0,b1,b2]

private theorem workEdgeLine3 {x:ℕ→ℚ} {z ee db dt du ix sl back j l g:ℚ}
    (base:Base73 x z ee db dt du ix sl back j l g)
    (p:EdgeLine3 x db (2*dt+du)) :
    Work73 x db dt du ix back j l g := by
 unfold Work73
 simp only [EdgeLine3,qDegree,yDegree,uDegree] at p
 obtain ⟨b0,b1,b2,b3⟩:=p
 exfalso;linarith only [base.a1,base.a2,base.a3,base.a4,base.a5,base.a7,base.a10,base.a11,base.a24,base.a25,base.a26,base.a27,base.a31,base.a33,base.a48,b1,b3]

private theorem workEdgeLine4 {x:ℕ→ℚ} {z ee db dt du ix sl back j l g:ℚ}
    (base:Base73 x z ee db dt du ix sl back j l g)
    (p:EdgeLine4 x db (2*dt+du)) :
    Work73 x db dt du ix back j l g := by
 unfold Work73
 simp only [EdgeLine4,qDegree,yDegree,uDegree] at p
 obtain ⟨b0,b1,b2,b3,b4,b5⟩:=p
 exfalso;linarith only [base.a1,base.a3,base.a4,base.a7,base.a10,base.a11,base.a21,base.a26,base.a27,base.a30,base.a31,base.a33,base.a42,base.a43,base.a45,base.a46,base.a48,base.a66,base.a67,b1,b4]

private theorem workEdgeLine5 {x:ℕ→ℚ} {z ee db dt du ix sl back j l g:ℚ}
    (base:Base73 x z ee db dt du ix sl back j l g)
    (p:EdgeLine5 x db (2*dt+du)) :
    Work73 x db dt du ix back j l g := by
 unfold Work73
 simp only [EdgeLine5,qDegree,yDegree,uDegree] at p
 obtain ⟨b0,b1,b2,b3,b4,b5⟩:=p
 refine ⟨?_,?_⟩
 ·by_contra! h
  obtain ⟨bad0,bad1,bad2,bad3,bad5⟩:=h
  linarith only [base.a2,base.a4,base.a5,base.a6,base.a7,base.a10,base.a11,base.a26,base.a27,base.a29,base.a30,base.a41,base.a44,base.a45,base.a47,base.a54,base.a66,base.a67,b1,b4,b5,bad5]
 ·linarith only [base.a4,base.a5,base.a7,base.a10,base.a11,base.a24,base.a26,base.a27,base.a30,base.a31,base.a42,base.a44,base.a45,base.a46,base.a48,base.a66,base.a67,b3,b4,b5]

private theorem workEdgeLine6 {x:ℕ→ℚ} {z ee db dt du ix sl back j l g:ℚ}
    (base:Base73 x z ee db dt du ix sl back j l g)
    (p:(EdgeLine6 x db (2*dt+du) ∧ FloorEdgeLine6 x db (2*dt+du) back)) :
    Work73 x db dt du ix back j l g := by
 unfold Work73
 obtain ⟨p,extra⟩:=p
 unfold FloorEdgeLine6 at extra
 simp only [EdgeLine6,qDegree,yDegree,uDegree] at p
 obtain ⟨b0,b1,b2,b3,b4,b5⟩:=p
 refine ⟨?_,?_⟩
 ·by_contra! h
  obtain ⟨bad0,bad1,bad2,bad3,bad5⟩:=h
  linarith only [base.a1,base.a3,base.a4,base.a5,base.a6,base.a7,base.a10,base.a11,base.a26,base.a27,base.a30,base.a41,base.a45,base.a46,base.a48,base.a67,b4,b5,extra,bad0,bad1]
 ·linarith only [base.a4,base.a7,base.a10,base.a11,base.a26,base.a27,base.a30,base.a31,base.a33,base.a42,base.a43,base.a44,base.a45,base.a46,base.a48,base.a67,b2,b3,b4,extra]

private theorem workEdgeLine7 {x:ℕ→ℚ} {z ee db dt du ix sl back j l g:ℚ}
    (base:Base73 x z ee db dt du ix sl back j l g)
    (p:(EdgeLine7 x db (2*dt+du) ∧ FloorEdgeLine7 x db (2*dt+du) back)) :
    Work73 x db dt du ix back j l g := by
 unfold Work73
 obtain ⟨p,extra⟩:=p
 unfold FloorEdgeLine7 at extra
 simp only [EdgeLine7,qDegree,yDegree,uDegree] at p
 obtain ⟨b0,b1,b2⟩:=p
 refine ⟨?_,?_⟩
 ·by_contra! h
  obtain ⟨bad0,bad1,bad2,bad3,bad5⟩:=h
  linarith only [base.a3,base.a4,base.a5,base.a6,base.a7,base.a10,base.a11,base.a26,base.a27,base.a29,base.a30,base.a41,base.a44,base.a45,base.a46,base.a54,base.a67,b0,b1,b2,extra,bad5]
 ·linarith only [base.a2,base.a10,base.a11,base.a26,base.a27,base.a30,base.a31,base.a33,base.a38,base.a42,base.a43,base.a44,base.a45,base.a46,base.a48,base.a67,b0,b1,extra]

private theorem workEdgeLine8 {x:ℕ→ℚ} {z ee db dt du ix sl back j l g:ℚ}
    (base:Base73 x z ee db dt du ix sl back j l g)
    (p:(EdgeLine8 x db (2*dt+du) ∧ FloorEdgeLine8 x db (2*dt+du) back)) :
    Work73 x db dt du ix back j l g := by
 unfold Work73
 obtain ⟨p,extra⟩:=p
 unfold FloorEdgeLine8 at extra
 simp only [EdgeLine8,qDegree,yDegree,uDegree] at p
 obtain ⟨b0,b1,b2,b3,b4⟩:=p
 refine ⟨?_,?_⟩
 ·by_contra! h
  obtain ⟨bad0,bad1,bad2,bad3,bad5⟩:=h
  linarith only [base.a2,base.a4,base.a5,base.a6,base.a7,base.a10,base.a11,base.a26,base.a27,base.a30,base.a41,base.a44,base.a45,base.a46,base.a48,base.a67,b1,b3,b4,extra,bad1]
 ·linarith only [base.a1,base.a4,base.a5,base.a6,base.a7,base.a10,base.a11,base.a26,base.a27,base.a30,base.a42,base.a43,base.a45,base.a46,base.a48,base.a67,b1,b3,b4,extra]

private theorem workEdgeLine9 {x:ℕ→ℚ} {z ee db dt du ix sl back j l g:ℚ}
    (base:Base73 x z ee db dt du ix sl back j l g)
    (p:(EdgeLine9 x db (2*dt+du) ∧ FloorEdgeLine9 x db (2*dt+du) back)) :
    Work73 x db dt du ix back j l g := by
 unfold Work73
 obtain ⟨p,extra⟩:=p
 unfold FloorEdgeLine9 at extra
 simp only [EdgeLine9,qDegree,yDegree,uDegree] at p
 obtain ⟨b0,b1,b2,b3,b4⟩:=p
 refine ⟨?_,?_⟩
 ·by_contra! h
  obtain ⟨bad0,bad1,bad2,bad3,bad5⟩:=h
  linarith only [base.a3,base.a4,base.a10,base.a11,base.a26,base.a27,base.a30,base.a31,base.a33,base.a34,base.a41,base.a45,base.a46,base.a48,base.a67,b0,b3,extra,bad0,bad1,bad2]
 ·linarith only [base.a4,base.a10,base.a11,base.a26,base.a27,base.a29,base.a30,base.a31,base.a33,base.a34,base.a42,base.a43,base.a44,base.a45,base.a46,base.a48,base.a52,base.a67,b0,b1,extra]

private theorem workEdgeLine10 {x:ℕ→ℚ} {z ee db dt du ix sl back j l g:ℚ}
    (base:Base73 x z ee db dt du ix sl back j l g)
    (p:(EdgeLine10 x db (2*dt+du) ∧ FloorEdgeLine10 x db (2*dt+du) back)) :
    Work73 x db dt du ix back j l g := by
 unfold Work73
 obtain ⟨p,extra⟩:=p
 unfold FloorEdgeLine10 at extra
 simp only [EdgeLine10,qDegree,yDegree,uDegree] at p
 obtain ⟨b0,b1,b2,b3,b4⟩:=p
 refine ⟨?_,?_⟩
 ·by_contra! h
  obtain ⟨bad0,bad1,bad2,bad3,bad5⟩:=h
  linarith only [base.a4,base.a7,base.a10,base.a11,base.a26,base.a27,base.a30,base.a31,base.a33,base.a41,base.a45,base.a46,base.a48,base.a67,b0,b3,b4,extra,bad0,bad1,bad2]
 ·linarith only [base.a4,base.a7,base.a10,base.a11,base.a26,base.a27,base.a29,base.a30,base.a31,base.a33,base.a42,base.a44,base.a45,base.a46,base.a48,base.a52,base.a67,b0,b2,b3,extra]

private theorem workEdgeLine11 {x:ℕ→ℚ} {z ee db dt du ix sl back j l g:ℚ}
    (base:Base73 x z ee db dt du ix sl back j l g)
    (p:(EdgeLine11 x db (2*dt+du) ∧ FloorEdgeLine11 x db (2*dt+du) back)) :
    Work73 x db dt du ix back j l g := by
 unfold Work73
 obtain ⟨p,extra⟩:=p
 unfold FloorEdgeLine11 at extra
 simp only [EdgeLine11,qDegree,yDegree,uDegree] at p
 obtain ⟨b0,b1,b2⟩:=p
 refine ⟨?_,?_⟩
 ·by_contra! h
  obtain ⟨bad0,bad1,bad2,bad3,bad5⟩:=h
  linarith only [base.a4,base.a5,base.a6,base.a7,base.a10,base.a11,base.a26,base.a27,base.a29,base.a30,base.a41,base.a44,base.a45,base.a46,base.a54,base.a67,b0,b1,b2,extra,bad1,bad5]
 ·linarith only [base.a3,base.a10,base.a11,base.a26,base.a27,base.a29,base.a30,base.a31,base.a33,base.a38,base.a42,base.a44,base.a45,base.a46,base.a48,base.a54,base.a67,b0,b1,extra]

private theorem workEdgeLine12 {x:ℕ→ℚ} {z ee db dt du ix sl back j l g:ℚ}
    (base:Base73 x z ee db dt du ix sl back j l g)
    (p:(EdgeLine12 x db (2*dt+du) ∧ FloorEdgeLine12 x db (2*dt+du) back)) :
    Work73 x db dt du ix back j l g := by
 unfold Work73
 obtain ⟨p,extra⟩:=p
 unfold FloorEdgeLine12 at extra
 simp only [EdgeLine12,qDegree,yDegree,uDegree] at p
 obtain ⟨b0,b1,b2,b3,b4⟩:=p
 refine ⟨?_,?_⟩
 ·by_contra! h
  obtain ⟨bad0,bad1,bad2,bad3,bad5⟩:=h
  linarith only [base.a4,base.a5,base.a6,base.a7,base.a10,base.a11,base.a26,base.a27,base.a30,base.a41,base.a45,base.a46,base.a48,base.a67,b0,b2,b4,extra,bad0,bad1,bad2]
 ·linarith only [base.a10,base.a11,base.a24,base.a26,base.a27,base.a30,base.a31,base.a33,base.a38,base.a42,base.a44,base.a45,base.a46,base.a48,base.a67,b0,b2,b3,extra]

private theorem workEdgeLine13 {x:ℕ→ℚ} {z ee db dt du ix sl back j l g:ℚ}
    (base:Base73 x z ee db dt du ix sl back j l g)
    (p:(EdgeLine13 x db (2*dt+du) ∧ FloorEdgeLine13 x db (2*dt+du) back)) :
    Work73 x db dt du ix back j l g := by
 unfold Work73
 obtain ⟨p,extra⟩:=p
 unfold FloorEdgeLine13 at extra
 simp only [EdgeLine13,qDegree,yDegree,uDegree] at p
 obtain ⟨b0,b1,b2⟩:=p
 refine ⟨?_,?_⟩
 ·by_contra! h
  obtain ⟨bad0,bad1,bad2,bad3,bad5⟩:=h
  linarith only [base.a2,base.a4,base.a5,base.a6,base.a7,base.a10,base.a11,base.a26,base.a27,base.a30,base.a41,base.a44,base.a45,base.a46,base.a48,base.a67,b0,b1,b2,extra,bad1]
 ·linarith only [base.a4,base.a6,base.a7,base.a10,base.a11,base.a26,base.a27,base.a30,base.a33,base.a42,base.a43,base.a44,base.a45,base.a46,base.a48,base.a67,b0,b1,b2,extra]

private theorem workEdgeLine14 {x:ℕ→ℚ} {z ee db dt du ix sl back j l g:ℚ}
    (base:Base73 x z ee db dt du ix sl back j l g)
    (p:(EdgeLine14 x db (2*dt+du) ∧ FloorEdgeLine14 x db (2*dt+du) back)) :
    Work73 x db dt du ix back j l g := by
 unfold Work73
 obtain ⟨p,extra⟩:=p
 unfold FloorEdgeLine14 at extra
 simp only [EdgeLine14,qDegree,yDegree,uDegree] at p
 obtain ⟨b0,b1,b2,b3⟩:=p
 refine ⟨?_,?_⟩
 ·by_contra! h
  obtain ⟨bad0,bad1,bad2,bad3,bad5⟩:=h
  linarith only [base.a3,base.a4,base.a5,base.a6,base.a7,base.a10,base.a11,base.a26,base.a27,base.a30,base.a41,base.a44,base.a45,base.a46,base.a48,base.a67,b0,b2,b3,extra,bad1]
 ·linarith only [base.a10,base.a11,base.a25,base.a26,base.a27,base.a30,base.a31,base.a33,base.a38,base.a42,base.a43,base.a44,base.a45,base.a46,base.a48,base.a67,b0,b2,extra]

private theorem workEdgeLine15 {x:ℕ→ℚ} {z ee db dt du ix sl back j l g:ℚ}
    (base:Base73 x z ee db dt du ix sl back j l g)
    (p:(EdgeLine15 x db (2*dt+du) ∧ FloorEdgeLine15 x db (2*dt+du) back)) :
    Work73 x db dt du ix back j l g := by
 unfold Work73
 obtain ⟨p,extra⟩:=p
 unfold FloorEdgeLine15 at extra
 simp only [EdgeLine15,qDegree,yDegree,uDegree] at p
 obtain ⟨b0,b1,b2⟩:=p
 refine ⟨?_,?_⟩
 ·by_contra! h
  obtain ⟨bad0,bad1,bad2,bad3,bad5⟩:=h
  linarith only [base.a4,base.a5,base.a6,base.a7,base.a10,base.a11,base.a26,base.a27,base.a29,base.a30,base.a41,base.a44,base.a45,base.a46,base.a54,base.a67,b0,b1,b2,extra,bad1,bad5]
 ·linarith only [base.a4,base.a5,base.a6,base.a7,base.a10,base.a11,base.a24,base.a26,base.a27,base.a30,base.a42,base.a44,base.a45,base.a46,base.a48,base.a67,b0,b1,b2,extra]

theorem work73 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
    (gate:StableGuard72 x z) (fit:FitsBare69 x z)
    (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
    (bill:Bill73 x z db dt du back) :
    ∀ j l g : ℚ, 0≤j → j≤dt → j≤x 5 → 0≤l → l≤x 4 → 0≤g → g≤db →
    -340868128000+1100000*x 1+20000*back+3863250*x 4+1413000*x 5-1336750*x 6-8000000*db-9680000*dt-1120000*du-8400000*ix-5519750*j-8100000*l+12000000*g≤0 →
    (1384613170649856 - (4398279200)*x 1 - (80038240)*back - (3046649318)*x 4 - (5673928600)*x 5 + (5315231162)*x 6 - (7225152160)*db - (1284435840)*dt + (4478317440)*du - (6403059200)*ix - (17925441118)*j - (12200000000)*l + (20840000000)*g < 0 ∨
     1284076797476992 - (4080424400)*x 1 - (87101680)*back - (2577184851)*x 4 - (2789394400)*x 5 + (4978354149)*x 6 - (7862777960)*db - (2103794880)*dt + (4167526080)*du - (6968134400)*ix - (19906763251)*j - (12200000000)*l + (20840000000)*g < 0 ∨
     1384613170649856 - (4398279200)*x 1 - (80038240)*back - (5478925358)*x 4 - (5673928600)*x 5 + (5315231162)*x 6 - (7225152160)*db - (1284435840)*dt + (4478317440)*du - (6403059200)*ix - (17925546518)*j - (7600000000)*l + (20840000000)*g < 0 ∨
     1200856251791488 - (3807119600)*x 1 - (93175120)*back - (2173094689)*x 4 - (3814346440)*x 5 + (4687838271)*x 6 - (8411034840)*db - (2808313920)*dt + (3900294720)*du - (7454009600)*ix - (17745870769)*j - (12200000000)*l + (20840000000)*g < 0 ∨
     1314669249190016-4178553200*x 1-84921040*back-2717975113*x 4-4976208520*x 5+5074039447*x 6-7665929200*db-1850840640*dt+4263474240*du-6793683200*ix-18059411353*j-12200000000*l+20840000000*g<0) ∧
    -1721884029350144 + (3601720800)*x 1 - (80038240)*back + (8753350682)*x 4 + (34526071400)*x 5 + (12915231162)*x 6 - (7225152160)*db - (6883288640)*dt - (3521682560)*du + (8003824000)*ix - (10525441118)*j ≤ 0 := by
 intro j l g jn hn jn1 ln l1 gn gd hbad
 obtain ⟨core,⟨en,tail⟩,roof,dn,tn,un,sn,si,ht,ha,hb,hm,bn,floor⟩:=mv
 obtain ⟨ixn,r0,r1,r2,r3,_,_,r4,r5⟩:=roof
 obtain ⟨row,hz,short39,tight42,op1,op2,op3⟩:=core
 unfold evenObjective47 at op1
 unfold leadingObjective at op2
 unfold directObjective at op3
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
 unfold terminalSmall.Predicate0 at n0
 unfold terminalSmall.Predicate1 at n1
 unfold terminalSmall.Predicate2 at n3
 unfold terminalSmall.Predicate8 at p8
 unfold terminalSmall.Predicate9 at p9
 unfold terminalSmall.Predicate10 at p10
 unfold terminalSmall.Predicate11 at p11
 unfold terminalSmall.Predicate12 at p12
 unfold terminalSmall.Predicate13 at p13
 unfold terminalSmall.Predicate14 at p14
 unfold terminalSmall.Predicate15 at p15
 unfold terminalSmall.Predicate16 at p16
 unfold terminalSmall.Predicate17 at p17
 unfold sRow qDegree at s
 have base:Base73 x z ee db dt du ix sl back j l g:=
  ⟨n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,odd,op1,bn,dn,tn,un,sn,ht,ha,hb,ixn,r0,r4,bound,jn,hn,jn1,ln,l1,gn,gd,gate.short41b,gate.short63,gate.cross15,gate.crossFour68,floor,hbad⟩
 rcases bill with p|p
 ·rcases p with p|p|p|p|p|p|p
  ·exact workLLNarrow70 base p
  ·exact workLLShort70 base p
  ·exact workLLArc70 base p
  ·exact workLLLow70 base p
  ·exact workLLDeep70 base p
  ·exact workLLWide70 base p
  ·exact workLLBroad70 base p
 ·rcases p with p|p|p|p|p|p|p|p|p|p|p|p|p|p|p|p
  ·exact workEdgeLine0 base p
  ·exact workEdgeLine1 base p
  ·exact workEdgeLine2 base p
  ·exact workEdgeLine3 base p
  ·exact workEdgeLine4 base p
  ·exact workEdgeLine5 base p
  ·exact workEdgeLine6 base p
  ·exact workEdgeLine7 base p
  ·exact workEdgeLine8 base p
  ·exact workEdgeLine9 base p
  ·exact workEdgeLine10 base p
  ·exact workEdgeLine11 base p
  ·exact workEdgeLine12 base p
  ·exact workEdgeLine13 base p
  ·exact workEdgeLine14 base p
  ·exact workEdgeLine15 base p
end ProximityPrize.SubmissionBinaryLower.T60
