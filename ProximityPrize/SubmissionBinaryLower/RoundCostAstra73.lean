import ProximityPrize.SubmissionBinaryLower.Round71
import ProximityPrize.SubmissionBinaryLower.TMiddle69
namespace ProximityPrize.SubmissionBinaryLower.T60
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {i b v k r e w g a z u n D c y zh : ℤ}
private theorem far73
    (h0 : 0≤ i)
    (h1 : 0≤v)
    (h2 : i+v≤1)
    (h3 : 0≤b)
    (h4 : b≤ i)
    (h5 : 0≤e)
    (h7 : 0≤c)
    (h8 : 0≤(c%2))
    (h11 : 4*c+(c%2)≤a)
    (h12 : 2*c+(c%2)≤k+i)
    (h13 : 3*c+(c%2)≤2*k-w+3*i-b-4*v)
    (h19 : 32≤g)
    (h20 : v≤e)
    (h22 : g≤r)
    (h23 : -359+79*e≤79*D+140*y)
    (d0 : 2*g+3*c≤r+i ∨ a+2*g≤w+r)
    (d1 : w≤r+i ∨ 2*w+e≤r+2*g+2*i ∨ 10*w+4*e≤8*r+8*g+10*i+4)
    (bad : 339*k+122*r-43*e-58*w-219*g+692*i-160*b-538*v+79*D+140*y-973*c≤ -1)
    : False := by
  rcases d0 with s0_00 | s0_10
  · linarith only [h0, h2, h4, h7, h8, h12, h13, h19, h20, h23, s0_00, bad]
  · rcases d1 with s1_00 | s1_10 | s1_20
    · linarith only [h0, h1, h3, h5, h8, h11, h13, h19, h22, h23, s0_10, s1_00, bad]
    · linarith only [h0, h1, h3, h5, h8, h11, h13, h19, h22, h23, s0_10, s1_10, bad]
    · linarith only [h0, h1, h3, h5, h8, h11, h13, h19, h22, h23, s0_10, s1_20, bad]

private theorem main73
    (h0 : 0≤ i)
    (h1 : 0≤v)
    (h3 : 0≤b)
    (h5 : 0≤e)
    (h7 : 0≤c)
    (h8 : 0≤(c%2))
    (h11 : 4*c+(c%2)≤a)
    (h13 : 3*c+(c%2)≤2*k-w+3*i-b-4*v)
    (h19 : 32≤g)
    (h22 : w=2*g+a-r)
    (h23 : w≤2*r+i-4*v)
    (h24 : 5*w≤4*g+4*r-2*e+5*i+2)
    (h26 : -359+79*e≤79*D+140*y)
    (h29 : c=2*(c/2)+(c%2))
    (bad : 339*k+122*r-43*e-58*w-219*g+692*i-160*b-538*v+79*D+140*y-973*c≤ -1)
    : False := by
  rcases le_or_gt (k-2*c) (21) with s0_0 | s0_1
  · linarith only [h0, h1, h3, h5, h7, h8, h11, h13, h19, h22, h26, s0_0, bad]
  · have s0_1 : 22≤(k-2*c) := s0_1
    rcases le_or_gt (c/2) (0) with s1_0 | s1_1
    · linarith only [h0, h1, h3, h5, h8, h11, h13, h22, h23, h26, h29, s0_1, s1_0, bad]
    · have s1_1 : 1≤(c/2) := s1_1
      linarith only [h0, h1, h3, h5, h8, h11, h13, h19, h22, h24, h26, h29, s1_1, bad]

private theorem nearPart73_0
    (h1 : 0≤v)
    (h3 : 0≤b)
    (h7 : 0≤c)
    (h8 : 0≤(c%2))
    (h11 : 4*c+(c%2)≤a)
    (h13 : 3*c+(c%2)≤2*k-w+3*i-b-4*v)
    (h18 : -2≤y)
    (h19 : 32≤g)
    (h22 : k=r-w)
    (h26 : n-1≤D)
    (h28 : D-8≤y)
    (h30 : 0≤((n+e-g)%2))
    (h35 : n-D≤2-e-((n+e-g)%2))
    (bad : 339*k+122*r-43*e-58*w-219*g+692*i-160*b-538*v+79*D+140*y-973*c≤ -1)
    (s0_00 : a+2*g-w-r≤n)
    (s1_0 : (k-2*c)≤11)
    : False := by
  rcases le_or_gt i (0) with s2_0 | s2_1
  · linarith only [h1, h3, h7, h8, h11, h13, h19, h22, h26, h28, h30, h35, s0_00, s1_0, s2_0, bad]
  · have s2_1 : 1≤ i := s2_1
    linarith only [h1, h3, h7, h8, h11, h13, h18, h19, h22, h26, h28, h30, h35, s0_00, s2_1, bad]

private theorem nearPart73_1
    (h0 : 0≤ i)
    (h1 : 0≤v)
    (h2 : i+v≤1)
    (h3 : 0≤b)
    (h4 : b≤ i)
    (h6 : e≤1)
    (h7 : 0≤c)
    (h8 : 0≤(c%2))
    (h10 : (c%2)≤c)
    (h11 : 4*c+(c%2)≤a)
    (h13 : 3*c+(c%2)≤2*k-w+3*i-b-4*v)
    (h18 : -2≤y)
    (h19 : 32≤g)
    (h22 : k=r-w)
    (h24 : 0≤D)
    (h26 : n-1≤D)
    (h27 : -2*e≤y)
    (h28 : D-8≤y)
    (h30 : 0≤((n+e-g)%2))
    (h33 : n+e-g-8*((n+e-g)/8)≤6-5*((n+e-g)%2))
    (h34 : n-D≤e+((n+e-g)%2))
    (h35 : n-D≤2-e-((n+e-g)%2))
    (h36 : g=32*(g/32))
    (h37 : r=2*((r-e)/2)+e)
    (h38 : c=2*(c/2)+(c%2))
    (bad : 339*k+122*r-43*e-58*w-219*g+692*i-160*b-538*v+79*D+140*y-973*c≤ -1)
    (s0_00 : a+2*g-w-r≤n)
    (s1_1 : 12≤(k-2*c))
    (s2_0 : ((n+e-g)/8)≤ -4)
    (s3_0 : (k-2*c)≤12)
    : False := by
  rcases le_or_gt (g/32) (1) with s4_0 | s4_1
  · rcases le_or_gt (r-3*c+c%2) (35) with s5_0 | s5_1
    · linarith only [h0, h4, h7, h8, h11, h13, h19, h22, h27, h30, h33, h34, s0_00, s1_1, s2_0, s5_0, bad]
    · have s5_1 : 36≤(r-3*c+c%2) := s5_1
      rcases le_or_gt ((n+e-g)/8) (-5) with s6_0 | s6_1
      · linarith only [h1, h3, h7, h8, h11, h13, h18, h22, h24, h26, h27, h30, h33, s0_00, s3_0, s6_0, bad]
      · have s6_1 : -4≤((n+e-g)/8) := s6_1
        rcases le_or_gt ((r-e)/2) (17) with s7_0 | s7_1
        · linarith only [h6, h7, h10, h37, s5_1, s7_0]
        · have s7_1 : 18≤((r-e)/2) := s7_1
          rcases le_or_gt (c/2) (0) with s8_0 | s8_1
          · linarith only [h1, h3, h11, h13, h18, h22, h26, h27, h33, h34, h36, h37, h38, s0_00, s2_0, s3_0, s4_0, s7_1, s8_0, bad]
          · have s8_1 : 1≤(c/2) := s8_1
            linarith only [h0, h1, h4, h8, h11, h13, h18, h22, h27, h30, h35, h36, h38, s0_00, s4_0, s5_1, s8_1, bad]
  · have s4_1 : 2≤(g/32) := s4_1
    linarith only [h1, h2, h3, h7, h8, h11, h13, h22, h26, h28, h30, h35, h36, s0_00, s3_0, s4_1, bad]

private theorem nearPart73_2
    (h0 : 0≤ i)
    (h1 : 0≤v)
    (h3 : 0≤b)
    (h4 : b≤ i)
    (h7 : 0≤c)
    (h8 : 0≤(c%2))
    (h11 : 4*c+(c%2)≤a)
    (h13 : 3*c+(c%2)≤2*k-w+3*i-b-4*v)
    (h18 : -2≤y)
    (h22 : k=r-w)
    (h26 : n-1≤D)
    (h28 : D-8≤y)
    (h30 : 0≤((n+e-g)%2))
    (h32 : ((n+e-g)%2)≤n+e-g-8*((n+e-g)/8))
    (h33 : n+e-g-8*((n+e-g)/8)≤6-5*((n+e-g)%2))
    (h35 : n-D≤2-e-((n+e-g)%2))
    (h36 : g=32*(g/32))
    (bad : 339*k+122*r-43*e-58*w-219*g+692*i-160*b-538*v+79*D+140*y-973*c≤ -1)
    (s0_00 : a+2*g-w-r≤n)
    (s2_0 : ((n+e-g)/8)≤ -4)
    (s3_1 : 13≤(k-2*c))
    : False := by
  rcases le_or_gt ((n+e-g)/8) (-5) with s4_0 | s4_1
  · linarith only [h0, h1, h3, h7, h8, h11, h13, h18, h22, h26, h28, h30, h33, h35, s0_00, s4_0, bad]
  · have s4_1 : -4≤((n+e-g)/8) := s4_1
    rcases le_or_gt (g/32) (1) with s5_0 | s5_1
    · linarith only [h0, h4, h7, h8, h11, h13, h18, h22, h26, h30, h33, h35, h36, s0_00, s2_0, s3_1, s5_0, bad]
    · have s5_1 : 2≤(g/32) := s5_1
      linarith only [h0, h1, h3, h7, h8, h11, h13, h22, h26, h28, h30, h32, h35, h36, s0_00, s4_1, s5_1, bad]

private theorem nearPart73_3
    (h0 : 0≤ i)
    (h4 : b≤ i)
    (h6 : e≤1)
    (h7 : 0≤c)
    (h8 : 0≤(c%2))
    (h10 : (c%2)≤c)
    (h11 : 4*c+(c%2)≤a)
    (h13 : 3*c+(c%2)≤2*k-w+3*i-b-4*v)
    (h18 : -2≤y)
    (h19 : 32≤g)
    (h22 : k=r-w)
    (h26 : n-1≤D)
    (h28 : D-8≤y)
    (h30 : 0≤((n+e-g)%2))
    (h32 : ((n+e-g)%2)≤n+e-g-8*((n+e-g)/8))
    (h35 : n-D≤2-e-((n+e-g)%2))
    (bad : 339*k+122*r-43*e-58*w-219*g+692*i-160*b-538*v+79*D+140*y-973*c≤ -1)
    (s0_00 : a+2*g-w-r≤n)
    (s1_1 : 12≤(k-2*c))
    (s2_1 : -3≤((n+e-g)/8))
    (d3 : c=0 ∨ v=0)
    : False := by
  rcases le_or_gt (r-3*c+c%2) (34) with s3_0 | s3_1
  · linarith only [h0, h4, h7, h8, h11, h13, h19, h22, h26, h28, h30, h35, s0_00, s1_1, s3_0, bad]
  · have s3_1 : 35≤(r-3*c+c%2) := s3_1
    rcases d3 with s4_00 | s4_10
    · linarith only [h0, h4, h6, h10, h11, h13, h18, h22, h28, h30, h32, h35, s0_00, s2_1, s3_1, s4_00, bad]
    · linarith only [h0, h4, h6, h10, h11, h18, h22, h28, h30, h32, h35, s0_00, s1_1, s2_1, s3_1, s4_10, bad]

private theorem nearPart73_4
    (h0 : 0≤ i)
    (h1 : 0≤v)
    (h2 : i+v≤1)
    (h3 : 0≤b)
    (h4 : b≤ i)
    (h6 : e≤1)
    (h10 : (c%2)≤c)
    (h13 : 3*c+(c%2)≤2*k-w+3*i-b-4*v)
    (h15 : e≤r-3*c+(c%2))
    (h22 : k=r-w)
    (h29 : 3*v≤r)
    (h44 : 3*v≤k+i-2*c)
    (bad : 339*k+122*r-43*e-58*w-219*g+692*i-160*b-538*v+79*D+140*y-973*c≤ -1)
    (s1_01 : g≤D)
    (s1_02 : g-2*e≤y)
    (s2_00 : c=0)
    : False := by
  rcases le_or_gt (k-2*c) (0) with s3_0 | s3_1
  · rcases le_or_gt i (0) with s4_0 | s4_1
    · linarith only [h1, h3, h10, h13, h15, h22, s1_01, s1_02, s2_00, s3_0, s4_0, bad]
    · have s4_1 : 1≤ i := s4_1
      linarith only [h2, h4, h6, h10, h13, h15, h22, s1_01, s1_02, s2_00, s4_1, bad]
  · have s3_1 : 1≤(k-2*c) := s3_1
    rcases le_or_gt v (0) with s4_0 | s4_1
    · linarith only [h0, h4, h6, h10, h15, h22, s1_01, s1_02, s2_00, s3_1, s4_0, bad]
    · have s4_1 : 1≤v := s4_1
      linarith only [h0, h4, h6, h22, h29, h44, s1_01, s1_02, s2_00, s4_1, bad]

private theorem nearPart73_5
    (h0 : 0≤ i)
    (h1 : 0≤v)
    (h3 : 0≤b)
    (h4 : b≤ i)
    (h6 : e≤1)
    (h10 : (c%2)≤c)
    (h12 : 2*c+(c%2)≤k+i)
    (h13 : 3*c+(c%2)≤2*k-w+3*i-b-4*v)
    (h15 : e≤r-3*c+(c%2))
    (h22 : k=r-w)
    (bad : 339*k+122*r-43*e-58*w-219*g+692*i-160*b-538*v+79*D+140*y-973*c≤ -1)
    (s1_01 : g≤D)
    (s1_02 : g-2*e≤y)
    (s2_10 : v=0)
    : False := by
  rcases le_or_gt (k-2*c) (0) with s3_0 | s3_1
  · rcases le_or_gt i (0) with s4_0 | s4_1
    · linarith only [h1, h3, h10, h12, h13, h15, h22, s1_01, s1_02, s3_0, s4_0, bad]
    · have s4_1 : 1≤ i := s4_1
      linarith only [h4, h6, h10, h12, h13, h15, h22, s1_01, s1_02, s2_10, s4_1, bad]
  · have s3_1 : 1≤(k-2*c) := s3_1
    linarith only [h0, h4, h6, h10, h12, h15, h22, s1_01, s1_02, s2_10, s3_1, bad]

private theorem nearPart73_6
    (h0 : 0≤ i)
    (h1 : 0≤v)
    (h2 : i+v≤1)
    (h3 : 0≤b)
    (h4 : b≤ i)
    (h6 : e≤1)
    (h8 : 0≤(c%2))
    (h10 : (c%2)≤c)
    (h13 : 3*c+(c%2)≤2*k-w+3*i-b-4*v)
    (h15 : e≤r-3*c+(c%2))
    (h21 : i≤e)
    (h22 : k=r-w)
    (h23 : g≤r+i+D)
    (h29 : 3*v≤r)
    (h30 : 0≤((n+e-g)%2))
    (h35 : n-D≤2-e-((n+e-g)%2))
    (h44 : 3*v≤k+i-2*c)
    (bad : 339*k+122*r-43*e-58*w-219*g+692*i-160*b-538*v+79*D+140*y-973*c≤ -1)
    (s0_10 : 2*g+3*c-r-i≤2*n)
    (s2_00 : g-2*e≤y)
    (s1_10 : n+1≤g)
    : False := by
  rcases le_or_gt (k-2*c) (1) with s4_0 | s4_1
  · rcases le_or_gt v (0) with s5_0 | s5_1
    · rcases le_or_gt (k-2*c) (0) with s6_0 | s6_1
      · rcases le_or_gt (r-3*c+c%2) (1) with s7_0 | s7_1
        · rcases le_or_gt (k-2*c) (-1) with s8_0 | s8_1
          · linarith only [h1, h2, h3, h13, h15, h21, h22, s8_0]
          · have s8_1 : 0≤(k-2*c) := s8_1
            linarith only [h4, h6, h8, h22, h23, h30, h35, s0_10, s1_10, s2_00, s5_0, s7_0, s8_1, bad]
        · have s7_1 : 2≤(r-3*c+c%2) := s7_1
          linarith only [h1, h3, h6, h10, h13, h22, h30, h35, s0_10, s1_10, s2_00, s6_0, s7_1, bad]
      · have s6_1 : 1≤(k-2*c) := s6_1
        linarith only [h0, h4, h6, h22, h23, h30, h35, s0_10, s1_10, s2_00, s5_0, s6_1, bad]
    · have s5_1 : 1≤v := s5_1
      linarith only [h2, h44, s4_0, s5_1]
  · have s4_1 : 2≤(k-2*c) := s4_1
    linarith only [h0, h4, h6, h22, h29, h30, h35, h44, s0_10, s1_10, s2_00, s4_1, bad]

private theorem nearPart73_7
    (h0 : 0≤ i)
    (h1 : 0≤v)
    (h3 : 0≤b)
    (h4 : b≤ i)
    (h7 : 0≤c)
    (h8 : 0≤(c%2))
    (h13 : 3*c+(c%2)≤2*k-w+3*i-b-4*v)
    (h20 : v≤e)
    (h21 : i≤e)
    (h22 : k=r-w)
    (h33 : n+e-g-8*((n+e-g)/8)≤6-5*((n+e-g)%2))
    (h34 : n-D≤e+((n+e-g)%2))
    (bad : 339*k+122*r-43*e-58*w-219*g+692*i-160*b-538*v+79*D+140*y-973*c≤ -1)
    (s0_10 : 2*g+3*c-r-i≤2*n)
    (s2_10 : 2*D-g+2*e≤y)
    (s3_0 : ((n+e-g)/8)≤ -1)
    (s4_0 : (k-2*c)≤4)
    (s5_0 : e≤0)
    : False := by
  rcases le_or_gt (D-g) (-7) with s6_0 | s6_1
  · linarith only [h1, h3, h8, h13, h21, h22, h33, h34, s0_10, s3_0, s4_0, s5_0, s6_0]
  · have s6_1 : -6≤(D-g) := s6_1
    rcases le_or_gt (k-2*c) (3) with s7_0 | s7_1
    · rcases le_or_gt (n-g) (-5) with s8_0 | s8_1
      · linarith only [h1, h3, h8, h13, h21, h22, s0_10, s5_0, s7_0, s8_0]
      · have s8_1 : -4≤(n-g) := s8_1
        rcases le_or_gt (k-2*c) (2) with s9_0 | s9_1
        · linarith only [h0, h1, h4, h7, h8, h13, h22, h33, h34, s0_10, s2_10, s3_0, s5_0, s9_0, bad]
        · have s9_1 : 3≤(k-2*c) := s9_1
          linarith only [h0, h4, h7, h20, h22, h33, h34, s0_10, s2_10, s3_0, s5_0, s8_1, s9_1, bad]
    · have s7_1 : 4≤(k-2*c) := s7_1
      linarith only [h0, h4, h7, h20, h22, h33, h34, s0_10, s2_10, s3_0, s5_0, s6_1, s7_1, bad]

private theorem nearPart73_8
    (h0 : 0≤ i)
    (h1 : 0≤v)
    (h2 : i+v≤1)
    (h3 : 0≤b)
    (h4 : b≤ i)
    (h7 : 0≤c)
    (h8 : 0≤(c%2))
    (h13 : 3*c+(c%2)≤2*k-w+3*i-b-4*v)
    (h22 : k=r-w)
    (h26 : n-1≤D)
    (h30 : 0≤((n+e-g)%2))
    (h33 : n+e-g-8*((n+e-g)/8)≤6-5*((n+e-g)%2))
    (h34 : n-D≤e+((n+e-g)%2))
    (h37 : r=2*((r-e)/2)+e)
    (h38 : c=2*(c/2)+(c%2))
    (bad : 339*k+122*r-43*e-58*w-219*g+692*i-160*b-538*v+79*D+140*y-973*c≤ -1)
    (s0_10 : 2*g+3*c-r-i≤2*n)
    (s2_10 : 2*D-g+2*e≤y)
    (s3_0 : ((n+e-g)/8)≤ -1)
    (s5_1 : 1≤e)
    (s6_0 : (k-2*c)≤3)
    : False := by
  rcases le_or_gt v (0) with s7_0 | s7_1
  · rcases le_or_gt ((r-e)/2) (2) with s8_0 | s8_1
    · linarith only [h4, h7, h8, h13, h22, h26, h30, h33, h34, h37, s0_10, s2_10, s3_0, s7_0, s8_0, bad]
    · have s8_1 : 3≤((r-e)/2) := s8_1
      rcases le_or_gt (c/2) (0) with s9_0 | s9_1
      · rcases le_or_gt ((n+e-g)/8) (-2) with s10_0 | s10_1
        · linarith only [h1, h2, h7, h8, h13, h22, h26, h30, h33, h34, s0_10, s2_10, s6_0, s10_0, bad]
        · have s10_1 : -1≤((n+e-g)/8) := s10_1
          rcases le_or_gt (k-2*c) (2) with s11_0 | s11_1
          · linarith only [h1, h3, h8, h13, h22, h26, h37, h38, s0_10, s2_10, s5_1, s8_1, s9_0, s11_0, bad]
          · have s11_1 : 3≤(k-2*c) := s11_1
            linarith only [h0, h4, h7, h8, h13, h22, h26, s0_10, s2_10, s5_1, s7_0, s11_1, bad]
      · have s9_1 : 1≤(c/2) := s9_1
        linarith only [h0, h4, h8, h13, h22, h26, h33, h34, h38, s0_10, s2_10, s3_0, s5_1, s7_0, s9_1, bad]
  · have s7_1 : 1≤v := s7_1
    linarith only [h2, h3, h8, h13, h22, h30, h33, s0_10, s3_0, s5_1, s6_0, s7_1]

private theorem nearPart73_9
    (h0 : 0≤ i)
    (h1 : 0≤v)
    (h2 : i+v≤1)
    (h4 : b≤ i)
    (h7 : 0≤c)
    (h8 : 0≤(c%2))
    (h10 : (c%2)≤c)
    (h13 : 3*c+(c%2)≤2*k-w+3*i-b-4*v)
    (h20 : v≤e)
    (h22 : k=r-w)
    (h26 : n-1≤D)
    (h28 : D-8≤y)
    (h30 : 0≤((n+e-g)%2))
    (h33 : n+e-g-8*((n+e-g)/8)≤6-5*((n+e-g)%2))
    (h34 : n-D≤e+((n+e-g)%2))
    (bad : 339*k+122*r-43*e-58*w-219*g+692*i-160*b-538*v+79*D+140*y-973*c≤ -1)
    (s0_10 : 2*g+3*c-r-i≤2*n)
    (s2_10 : 2*D-g+2*e≤y)
    (s4_1 : 5≤(k-2*c))
    : False := by
  rcases le_or_gt ((n+e-g)/8) (-2) with s5_0 | s5_1
  · linarith only [h0, h2, h4, h7, h8, h13, h22, h26, h28, h30, h33, h34, s0_10, s5_0, bad]
  · have s5_1 : -1≤((n+e-g)/8) := s5_1
    rcases le_or_gt (r-3*c+c%2) (14) with s6_0 | s6_1
    · rcases le_or_gt e (0) with s7_0 | s7_1
      · linarith only [h0, h4, h7, h8, h20, h22, h26, h28, s0_10, s4_1, s6_0, s7_0, bad]
      · have s7_1 : 1≤e := s7_1
        linarith only [h0, h4, h7, h8, h13, h20, h22, h26, s0_10, s2_10, s4_1, s7_1, bad]
    · have s6_1 : 15≤(r-3*c+c%2) := s6_1
      rcases le_or_gt (k-2*c) (5) with s7_0 | s7_1
      · rcases le_or_gt (D-g) (-9) with s8_0 | s8_1
        · linarith only [h1, h4, h7, h8, h13, h22, h26, h28, s0_10, s2_10, s7_0, s8_0, bad]
        · have s8_1 : -8≤(D-g) := s8_1
          linarith only [h0, h4, h10, h13, h20, h22, h26, h28, s0_10, s2_10, s6_1, s8_1, bad]
      · have s7_1 : 6≤(k-2*c) := s7_1
        linarith only [h0, h4, h7, h8, h13, h20, h22, h26, h28, s0_10, s2_10, s7_1, bad]

private theorem nearPart73_10
    (h0 : 0≤ i)
    (h1 : 0≤v)
    (h2 : i+v≤1)
    (h3 : 0≤b)
    (h4 : b≤ i)
    (h7 : 0≤c)
    (h8 : 0≤(c%2))
    (h10 : (c%2)≤c)
    (h13 : 3*c+(c%2)≤2*k-w+3*i-b-4*v)
    (h15 : e≤r-3*c+(c%2))
    (h21 : i≤e)
    (h22 : k=r-w)
    (h23 : g≤r+i+D)
    (h26 : n-1≤D)
    (h30 : 0≤((n+e-g)%2))
    (h32 : ((n+e-g)%2)≤n+e-g-8*((n+e-g)/8))
    (h34 : n-D≤e+((n+e-g)%2))
    (h35 : n-D≤2-e-((n+e-g)%2))
    (h44 : 3*v≤k+i-2*c)
    (bad : 339*k+122*r-43*e-58*w-219*g+692*i-160*b-538*v+79*D+140*y-973*c≤ -1)
    (s0_10 : 2*g+3*c-r-i≤2*n)
    (s1_10 : n+1≤g)
    (s2_10 : 2*D-g+2*e≤y)
    (s3_1 : 0≤((n+e-g)/8))
    : False := by
  rcases le_or_gt (k-2*c) (1) with s4_0 | s4_1
  · rcases le_or_gt v (0) with s5_0 | s5_1
    · rcases le_or_gt (k-2*c) (0) with s6_0 | s6_1
      · rcases le_or_gt (r-3*c+c%2) (1) with s7_0 | s7_1
        · rcases le_or_gt (k-2*c) (-1) with s8_0 | s8_1
          · linarith only [h1, h2, h3, h13, h15, h21, h22, s8_0]
          · have s8_1 : 0≤(k-2*c) := s8_1
            linarith only [h4, h8, h22, h23, h26, h32, h34, s0_10, s1_10, s2_10, s3_1, s5_0, s7_0, s8_1, bad]
        · have s7_1 : 2≤(r-3*c+c%2) := s7_1
          linarith only [h1, h3, h10, h13, h22, h26, h30, h32, h35, s0_10, s2_10, s3_1, s6_0, s7_1, bad]
      · have s6_1 : 1≤(k-2*c) := s6_1
        linarith only [h0, h4, h7, h22, h26, h30, h32, h34, s0_10, s2_10, s3_1, s5_0, s6_1, bad]
    · have s5_1 : 1≤v := s5_1
      linarith only [h2, h44, s4_0, s5_1]
  · have s4_1 : 2≤(k-2*c) := s4_1
    linarith only [h0, h4, h7, h22, h26, h30, h32, h34, h44, s0_10, s2_10, s3_1, s4_1, bad]

private theorem near73
    (h0 : 0≤ i)
    (h1 : 0≤v)
    (h2 : i+v≤1)
    (h3 : 0≤b)
    (h4 : b≤ i)
    (h6 : e≤1)
    (h7 : 0≤c)
    (h8 : 0≤(c%2))
    (h10 : (c%2)≤c)
    (h11 : 4*c+(c%2)≤a)
    (h12 : 2*c+(c%2)≤k+i)
    (h13 : 3*c+(c%2)≤2*k-w+3*i-b-4*v)
    (h15 : e≤r-3*c+(c%2))
    (h18 : -2≤y)
    (h19 : 32≤g)
    (h20 : v≤e)
    (h21 : i≤e)
    (h22 : k=r-w)
    (h23 : g≤r+i+D)
    (h24 : 0≤D)
    (h26 : n-1≤D)
    (h27 : -2*e≤y)
    (h28 : D-8≤y)
    (h29 : 3*v≤r)
    (h30 : 0≤((n+e-g)%2))
    (h32 : ((n+e-g)%2)≤n+e-g-8*((n+e-g)/8))
    (h33 : n+e-g-8*((n+e-g)/8)≤6-5*((n+e-g)%2))
    (h34 : n-D≤e+((n+e-g)%2))
    (h35 : n-D≤2-e-((n+e-g)%2))
    (h36 : g=32*(g/32))
    (h37 : r=2*((r-e)/2)+e)
    (h38 : c=2*(c/2)+(c%2))
    (h44 : 3*v≤k+i-2*c)
    (d0 : a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n)
    (d1 : g≤n∧g≤D∧g-2*e≤y ∨ n+1≤g)
    (d2 : g-2*e≤y ∨ 2*D-g+2*e≤y)
    (d3 : c=0 ∨ v=0)
    (bad : 339*k+122*r-43*e-58*w-219*g+692*i-160*b-538*v+79*D+140*y-973*c≤ -1)
    : False := by
  rcases d0 with s0_00 | s0_10
  · rcases le_or_gt (k-2*c) (11) with s1_0 | s1_1
    · exact nearPart73_0 h1 h3 h7 h8 h11 h13 h18 h19 h22 h26 h28 h30 h35 bad s0_00 s1_0
    · have s1_1 : 12≤(k-2*c) := s1_1
      rcases le_or_gt ((n+e-g)/8) (-4) with s2_0 | s2_1
      · rcases le_or_gt (k-2*c) (12) with s3_0 | s3_1
        · exact nearPart73_1 h0 h1 h2 h3 h4 h6 h7 h8 h10 h11 h13 h18 h19 h22 h24 h26 h27 h28 h30 h33 h34 h35 h36 h37 h38 bad s0_00 s1_1 s2_0 s3_0
        · have s3_1 : 13≤(k-2*c) := s3_1
          exact nearPart73_2 h0 h1 h3 h4 h7 h8 h11 h13 h18 h22 h26 h28 h30 h32 h33 h35 h36 bad s0_00 s2_0 s3_1
      · have s2_1 : -3≤((n+e-g)/8) := s2_1
        exact nearPart73_3 h0 h4 h6 h7 h8 h10 h11 h13 h18 h19 h22 h26 h28 h30 h32 h35 bad s0_00 s1_1 s2_1 d3
  · rcases d1 with ⟨s1_00,s1_01,s1_02⟩ | s1_10
    · rcases d3 with s2_00 | s2_10
      · exact nearPart73_4 h0 h1 h2 h3 h4 h6 h10 h13 h15 h22 h29 h44 bad s1_01 s1_02 s2_00
      · exact nearPart73_5 h0 h1 h3 h4 h6 h10 h12 h13 h15 h22 bad s1_01 s1_02 s2_10
    · rcases d2 with s2_00 | s2_10
      · rcases le_or_gt ((n+e-g)/8) (-1) with s3_0 | s3_1
        · linarith only [h0, h4, h7, h8, h13, h22, h26, h30, h33, h35, h44, s0_10, s2_00, s3_0, bad]
        · have s3_1 : 0≤((n+e-g)/8) := s3_1
          exact nearPart73_6 h0 h1 h2 h3 h4 h6 h8 h10 h13 h15 h21 h22 h23 h29 h30 h35 h44 bad s0_10 s2_00 s1_10
      · rcases le_or_gt ((n+e-g)/8) (-1) with s3_0 | s3_1
        · rcases le_or_gt (k-2*c) (4) with s4_0 | s4_1
          · rcases le_or_gt e (0) with s5_0 | s5_1
            · exact nearPart73_7 h0 h1 h3 h4 h7 h8 h13 h20 h21 h22 h33 h34 bad s0_10 s2_10 s3_0 s4_0 s5_0
            · have s5_1 : 1≤e := s5_1
              rcases le_or_gt (k-2*c) (3) with s6_0 | s6_1
              · exact nearPart73_8 h0 h1 h2 h3 h4 h7 h8 h13 h22 h26 h30 h33 h34 h37 h38 bad s0_10 s2_10 s3_0 s5_1 s6_0
              · have s6_1 : 4≤(k-2*c) := s6_1
                linarith only [h0, h4, h7, h8, h13, h20, h22, h26, s0_10, s2_10, s5_1, s6_1, bad]
          · have s4_1 : 5≤(k-2*c) := s4_1
            exact nearPart73_9 h0 h1 h2 h4 h7 h8 h10 h13 h20 h22 h26 h28 h30 h33 h34 bad s0_10 s2_10 s4_1
        · have s3_1 : 0≤((n+e-g)/8) := s3_1
          exact nearPart73_10 h0 h1 h2 h3 h4 h7 h8 h10 h13 h15 h21 h22 h23 h26 h30 h32 h34 h35 h44 bad s0_10 s1_10 s2_10 s3_1

private theorem zeroPart73_0
    (h0 : 0≤ i)
    (h1 : 0≤v)
    (h2 : i+v≤1)
    (h3 : 0≤b)
    (h4 : b≤ i)
    (h5 : 0≤e)
    (h8 : 0≤(c%2))
    (h12 : 2*c+(c%2)≤k+i)
    (h13 : 3*c+(c%2)≤2*k-w+3*i-b-4*v)
    (h14 : 3*c≤r)
    (h15 : e≤r-3*c+(c%2))
    (h19 : g=0)
    (h20 : w≤r+i)
    (h21 : v≤k+w+i)
    (h24 : -359+79*e≤79*D+140*y)
    (h29 : 0≤((k-r+w+e)%2))
    (h31 : ((k-r+w+e)%2)≤k-r+w+e-8*((k-r+w+e)/8))
    (h32 : k-r+w+e-8*((k-r+w+e)/8)≤4-3*((k-r+w+e)%2))
    (h33 : -2*((k-r+w+e)%2)≤y)
    (bad : 339*k+122*r-43*e-58*w-219*g+692*i-160*b-538*v+79*D+140*y-973*c≤ -1)
    (s0_00 : v=0)
    (s1_00 : r-k-w≤D)
    (s2_0 : (k-2*c)≤0)
    : False := by
  rcases le_or_gt ((k-r+w+e)/8) (-1) with s3_0 | s3_1
  · linarith only [h0, h4, h5, h8, h12, h14, h19, h21, h29, h32, h33, s0_00, s1_00, s3_0, bad]
  · have s3_1 : 0≤((k-r+w+e)/8) := s3_1
    rcases le_or_gt i (0) with s4_0 | s4_1
    · linarith only [h1, h3, h5, h13, h14, h15, h19, h20, h31, h33, s1_00, s2_0, s3_1, s4_0, bad]
    · have s4_1 : 1≤ i := s4_1
      rcases le_or_gt (k-2*c) (-1) with s5_0 | s5_1
      · linarith only [h1, h2, h3, h8, h13, h14, h15, h19, h20, h31, h33, s1_00, s3_1, s5_0, bad]
      · have s5_1 : 0≤(k-2*c) := s5_1
        linarith only [h4, h5, h13, h14, h15, h19, h20, h24, s0_00, s4_1, s5_1, bad]

private theorem zeroPart73_1
    (h0 : 0≤ i)
    (h4 : b≤ i)
    (h5 : 0≤e)
    (h10 : (c%2)≤c)
    (h13 : 3*c+(c%2)≤2*k-w+3*i-b-4*v)
    (h14 : 3*c≤r)
    (h15 : e≤r-3*c+(c%2))
    (h16 : (c%2)≤r-3*c+e)
    (h19 : g=0)
    (h20 : w≤r+i)
    (h24 : -359+79*e≤79*D+140*y)
    (h26 : 2*((k-r+w+e)%2)≤k+3*i+2*r+2*v)
    (h31 : ((k-r+w+e)%2)≤k-r+w+e-8*((k-r+w+e)/8))
    (h32 : k-r+w+e-8*((k-r+w+e)/8)≤4-3*((k-r+w+e)%2))
    (h33 : -2*((k-r+w+e)%2)≤y)
    (h34 : -((k-r+w+e)%2)-e≤D)
    (h35 : ((k-r+w+e)%2)+e-2≤D)
    (h38 : c=2*(c/2)+(c%2))
    (bad : 339*k+122*r-43*e-58*w-219*g+692*i-160*b-538*v+79*D+140*y-973*c≤ -1)
    (s0_00 : v=0)
    (s2_1 : 1≤(k-2*c))
    : False := by
  rcases le_or_gt ((k-r+w+e)/8) (0) with s3_0 | s3_1
  · rcases le_or_gt (c/2) (0) with s4_0 | s4_1
    · rcases le_or_gt (c%2) (0) with s5_0 | s5_1
      · linarith only [h0, h4, h5, h19, h20, h24, h26, h33, h34, h38, s0_00, s2_1, s4_0, s5_0, bad]
      · have s5_1 : 1≤(c%2) := s5_1
        linarith only [h0, h4, h10, h13, h16, h19, h24, h32, h33, h35, s0_00, s2_1, s3_0, s5_1, bad]
    · have s4_1 : 1≤(c/2) := s4_1
      linarith only [h0, h4, h5, h14, h15, h19, h24, h32, h33, h34, h38, s0_00, s2_1, s3_0, s4_1, bad]
  · have s3_1 : 1≤((k-r+w+e)/8) := s3_1
    linarith only [h0, h4, h5, h13, h14, h15, h19, h20, h24, h31, h33, h34, s0_00, s3_1, bad]

private theorem zeroPart73_2
    (h0 : 0≤ i)
    (h1 : 0≤v)
    (h3 : 0≤b)
    (h4 : b≤ i)
    (h7 : 0≤c)
    (h10 : (c%2)≤c)
    (h12 : 2*c+(c%2)≤k+i)
    (h13 : 3*c+(c%2)≤2*k-w+3*i-b-4*v)
    (h14 : 3*c≤r)
    (h15 : e≤r-3*c+(c%2))
    (h18 : -2≤y)
    (h19 : g=0)
    (h20 : w≤r+i)
    (h22 : 2*v≤r)
    (h23 : e+i+v≤1)
    (h24 : -359+79*e≤79*D+140*y)
    (h26 : 2*((k-r+w+e)%2)≤k+3*i+2*r+2*v)
    (h31 : ((k-r+w+e)%2)≤k-r+w+e-8*((k-r+w+e)/8))
    (h33 : -2*((k-r+w+e)%2)≤y)
    (bad : 339*k+122*r-43*e-58*w-219*g+692*i-160*b-538*v+79*D+140*y-973*c≤ -1)
    (s0_00 : v=0)
    (s1_10 : k-r+w≤D)
    (s2_1 : 0≤((k-r+w+e)/8))
    : False := by
  rcases le_or_gt e (0) with s3_0 | s3_1
  · rcases le_or_gt (k-2*c) (0) with s4_0 | s4_1
    · rcases le_or_gt i (0) with s5_0 | s5_1
      · linarith only [h1, h3, h13, h14, h15, h19, h20, h31, h33, s1_10, s2_1, s3_0, s4_0, s5_0, bad]
      · have s5_1 : 1≤ i := s5_1
        linarith only [h4, h13, h14, h15, h18, h19, h22, h31, h33, s1_10, s2_1, s3_0, s5_1, bad]
    · have s4_1 : 1≤(k-2*c) := s4_1
      linarith only [h0, h4, h14, h18, h19, h26, h31, h33, s0_00, s1_10, s2_1, s3_0, s4_1, bad]
  · have s3_1 : 1≤e := s3_1
    rcases le_or_gt (c%2) (0) with s4_0 | s4_1
    · rcases le_or_gt (k-2*c) (0) with s5_0 | s5_1
      · linarith only [h1, h3, h7, h13, h15, h19, h23, h31, h33, s1_10, s2_1, s3_1, s4_0, s5_0, bad]
      · have s5_1 : 1≤(k-2*c) := s5_1
        linarith only [h0, h4, h7, h15, h18, h19, h24, s0_00, s1_10, s3_1, s4_0, s5_1, bad]
    · have s4_1 : 1≤(c%2) := s4_1
      linarith only [h0, h4, h10, h12, h14, h15, h18, h19, h24, s0_00, s1_10, s4_1, bad]

private theorem zeroPart73_3
    (h0 : 0≤ i)
    (h3 : 0≤b)
    (h4 : b≤ i)
    (h8 : 0≤(c%2))
    (h13 : 3*c+(c%2)≤2*k-w+3*i-b-4*v)
    (h18 : -2≤y)
    (h19 : g=0)
    (h22 : 2*v≤r)
    (h23 : e+i+v≤1)
    (bad : 339*k+122*r-43*e-58*w-219*g+692*i-160*b-538*v+79*D+140*y-973*c≤ -1)
    (s0_10 : v=1)
    (s0_12 : k=1-2*w)
    (s0_13 : c=0)
    (d0 : r-k-w≤D ∨ k-r+w≤D)
    : False := by
  rcases d0 with s1_00 | s1_10
  · linarith only [h0, h4, h8, h13, h18, h19, h22, h23, s0_10, s0_12, s0_13, s1_00, bad]
  · linarith only [h0, h3, h8, h13, h18, h19, h22, h23, s0_10, s0_12, s0_13, s1_10, bad]

private theorem zero73
    (h0 : 0≤ i)
    (h1 : 0≤v)
    (h2 : i+v≤1)
    (h3 : 0≤b)
    (h4 : b≤ i)
    (h5 : 0≤e)
    (h7 : 0≤c)
    (h8 : 0≤(c%2))
    (h10 : (c%2)≤c)
    (h12 : 2*c+(c%2)≤k+i)
    (h13 : 3*c+(c%2)≤2*k-w+3*i-b-4*v)
    (h14 : 3*c≤r)
    (h15 : e≤r-3*c+(c%2))
    (h16 : (c%2)≤r-3*c+e)
    (h18 : -2≤y)
    (h19 : g=0)
    (h20 : w≤r+i)
    (h21 : v≤k+w+i)
    (h22 : 2*v≤r)
    (h23 : e+i+v≤1)
    (h24 : -359+79*e≤79*D+140*y)
    (h26 : 2*((k-r+w+e)%2)≤k+3*i+2*r+2*v)
    (h29 : 0≤((k-r+w+e)%2))
    (h31 : ((k-r+w+e)%2)≤k-r+w+e-8*((k-r+w+e)/8))
    (h32 : k-r+w+e-8*((k-r+w+e)/8)≤4-3*((k-r+w+e)%2))
    (h33 : -2*((k-r+w+e)%2)≤y)
    (h34 : -((k-r+w+e)%2)-e≤D)
    (h35 : ((k-r+w+e)%2)+e-2≤D)
    (h38 : c=2*(c/2)+(c%2))
    (d0 : r-k-w≤D ∨ k-r+w≤D)
    (d1 : v=0 ∨ v=1∧w≤0∧k=1-2*w∧c=0 ∨ v=1∧w≤0∧2+r-2*w≤2*k∧c=0)
    (bad : 339*k+122*r-43*e-58*w-219*g+692*i-160*b-538*v+79*D+140*y-973*c≤ -1)
    : False := by
  rcases d1 with s0_00 | ⟨s0_10,s0_11,s0_12,s0_13⟩ | ⟨s0_20,s0_21,s0_22,s0_23⟩
  · rcases d0 with s1_00 | s1_10
    · rcases le_or_gt (k-2*c) (0) with s2_0 | s2_1
      · exact zeroPart73_0 h0 h1 h2 h3 h4 h5 h8 h12 h13 h14 h15 h19 h20 h21 h24 h29 h31 h32 h33 bad s0_00 s1_00 s2_0
      · have s2_1 : 1≤(k-2*c) := s2_1
        exact zeroPart73_1 h0 h4 h5 h10 h13 h14 h15 h16 h19 h20 h24 h26 h31 h32 h33 h34 h35 h38 bad s0_00 s2_1
    · rcases le_or_gt ((k-r+w+e)/8) (-1) with s2_0 | s2_1
      · linarith only [h0, h4, h5, h8, h12, h14, h19, h21, h24, h32, h33, h34, s0_00, s2_0, bad]
      · have s2_1 : 0≤((k-r+w+e)/8) := s2_1
        exact zeroPart73_2 h0 h1 h3 h4 h7 h10 h12 h13 h14 h15 h18 h19 h20 h22 h23 h24 h26 h31 h33 bad s0_00 s1_10 s2_1
  · exact zeroPart73_3 h0 h3 h4 h8 h13 h18 h19 h22 h23 bad s0_10 s0_12 s0_13 d0
  · linarith only [h0, h4, h5, h8, h13, h19, h22, h24, s0_20, s0_22, s0_23, bad]

theorem cost8astra73 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4 ≤ 1) (yl: -2*((e+u)%2) ≤ y)
 (ny:u=0 → 0<n → 0<g → n-n%2 ≤ D ∧ D-8 ≤ y ∧ (g-2*e ≤ y ∨ 2*D-g+2*e ≤ y))
 (no:0<g → i≤e) (ca:4*c+c%2≤a) (cn:0≤c) (ck:2*c+c%2≤k+i) (cw:3*c+c%2≤2*k-w+3*i-b-4*v)
 (cr:3*c≤r) (cv:c=0∨v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g → r+i<2*g+3*c → w+r<a+2*g → u=0 ∧ 0<n ∧
   (a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n))
 (site:g=0 → i+v>0 → e=0)
 (zr:Z5.Round71 true (e+u) (zh+(e+u)))
 (sn:u=0 → 0<n → 0<g → Z5.Round71 true (e+n) (zh+e)) :
 let C : ℤ := if i=0 ∧ v=0 ∧ g=0 ∧ r=0 ∧ w=0 ∧ k=1 then 1 else 0
 1003*c + 10*(2*k-w-3*c-4*v-3*i-2*C) ≤
  359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*D+140*y := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 change (32:ℤ) ∣ g at gd
 change (32:ℤ) ∣ z at zd
 simp only [pow_zero, one_mul, Bool.cond_true] at ord cs
 change (e+u)%2=0 ∨ (e+u-1)%8=0 at zr
 have yy : -2 ≤ y := by clear * - yl; omega
 have cp : c%2 ≤ c := by clear * - cn; omega
 have pn : 0 ≤ c%2 := by omega
 have cd : c=2*(c/2)+c%2 := by omega
 have rp : e ≤ r-3*c+c%2 ∧ c%2 ≤ r-3*c+e := by clear * - en eu cr er; omega
 -- If e=1 the two parity losses cannot both occur.
 have dy0 : -359+79*e≤79*D+140*y := by clear * - lo yl en eu; omega
 dsimp only
 split
 · rename_i mark
   clear * - mark cr cn bi en eu er lo yy
   omega
 rename_i clean
 by_contra! contra
 have bad : 339*k+122*r-43*e-58*w-219*g+692*i-160*b-538*v+79*D+140*y-973*c≤ -1 :=
   by clear * - contra; omega
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz0,ve,ht⟩
 · have s0:=site g0
   have th:=mid.three g0
   have vw : v ≤ k+w+i := by clear * - ii iv vn z3 zero cw bn cn; omega
   have ve : 2*v≤r := by clear * - ii iv vn z3 rn; omega
   have ev : e+i+v≤1 := by clear * - s0 eu ii vn iv; omega
   have clean2 : 2*((k-r+w+e)%2)≤k+3*i+2*r+2*v := by
     clear * - g0 clean ii vn ki wi rn er en eu vw; omega
   refine zero73 ii vn iv bn bi en cn pn cp ck cw cr rp.1 rp.2 yy g0 wi vw ve ev dy0
     clean2 ?_ ?_ ?_ ?_ ?_ ?_ cd ?_ ?_ bad
   · omega
   · clear * - ord zd; omega
   · clear * - ord zd zr tw; omega
   · clear * - ord zd yl; omega
   · clear * - ord zd lo en eu; omega
   · clear * - ord zd lo en eu; omega
   · clear * - zl; omega
   · clear * - ii iv vn th cv z3; omega
 have gp : 0 < g := by clear * - ge; omega
 have g32 : 32 ≤ g := by clear * - ge gd; omega
 have ie := no gp
 have nv : v ≤ e := by clear * - ve vn en ii iv; omega
 have pay (kn:k=r-w) (lg:g-D≤r+i) (vr:v=1 → 2≤r) (un:u=0) (np:0<n) : False := by
   obtain ⟨nd,dy,alt⟩ := ny un np gp
   have nr := sn un np gp
   change (e+n)%2=0 ∨ (e+n-1)%8=0 at nr
   have pr : 3*v ≤ r := by clear * - vr er nv eu ii iv rn; omega
   have ep : -2*e ≤ y := by clear * - yl un en eu; omega
   have ch : a+2*g-w-r≤n ∨ 2*g+3*c-r-i≤2*n := by
     by_cases h : r+i<2*g+3*c
     · by_cases j : w+r<a+2*g
       · exact (strong gp h j).2.2
       · left; clear * - j np; omega
     · right; clear * - h np; omega
   refine near73 ii vn iv bn bi eu cn pn cp ca ck cw rp.1 yy g32 nv ie kn
     ?_ ?_ ?_ ep dy pr ?_ ?_ ?_ ?_ ?_ ?_ ?_ cd ?_ ch ?_ alt cv bad
   · clear * - lg; omega
   · clear * - lo un; omega
   · clear * - nd; omega
   · omega
   · clear * - gd; omega
   · clear * - gd nr; omega
   · clear * - gd nd eu en; omega
   · clear * - gd nd eu en; omega
   · clear * - gd; omega
   · clear * - er; omega
   · clear * - pr iv ii vn ck cw kn cv bn; omega
   · clear * - gd alt nd en; omega
 rcases ht with ⟨gr,_⟩|⟨kn,lg,vr,un,np,_⟩|⟨we,w1,w2,av⟩
 · by_cases h : 2*g+3*c ≤ r+i ∨ a+2*g ≤ w+r
   · exact far73 ii vn iv bn bi en cn pn ca ck cw g32 nv gr dy0 h mid.large bad
   obtain ⟨un,np,_⟩ := strong gp (lt_of_not_ge (not_or.mp h).1) (lt_of_not_ge (not_or.mp h).2)
   exact pay (by clear * - ord zz0 un; omega) (by clear * - gr lo un ii; omega)
      (by clear * - gr g32; omega) un np
 · exact pay kn lg vr un np
 · exact main73 ii vn bn en cn pn ca cw g32 we w1 w2 dy0 cd bad
end ProximityPrize.SubmissionBinaryLower.T60
