import ProximityPrize.SubmissionBinaryLower.ExteriorMixedPlan6407
import ProximityPrize.SubmissionBinaryLower.ExteriorHighArithmetic6407
import ProximityPrize.SubmissionBinaryLower.HomogeneousShearFast6407
import ProximityPrize.SubmissionBinaryLower.B6401IntSmallCerts
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407MixedRegular

open B6407HomogeneousShear B6401QuotInterp B6401ContactKerD
open B6407ExteriorIncidence (highCells)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 5000
set_option Elab.async false

private theorem join (f : ℕ→ℕ) (a b u v : ℕ)
    (left : (∑ i∈Finset.range a,f i)=u)
    (right : (∑ i∈Finset.range b,f (a+i))=v) :
    (∑ i∈Finset.range (a+b),f i)=u+v := by
  rw [Finset.sum_range_add,left,right]

attribute [local irreducible] shearCount rankKerD

private def row00SourceSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityShear 1048575 6325879059 774 5122 225335 k r

private theorem row00Source0 : (∑ i∈Finset.range 32,row00SourceSlice (0+i))=297069908324288 := by
  decide +kernel
private theorem row00Source1 : (∑ i∈Finset.range 32,row00SourceSlice (32+i))=294315831999424 := by
  decide +kernel
private theorem row00Source2 : (∑ i∈Finset.range 32,row00SourceSlice (64+i))=291558063785920 := by
  decide +kernel
private theorem row00Source3 : (∑ i∈Finset.range 32,row00SourceSlice (96+i))=288796603683776 := by
  decide +kernel
private theorem row00Source4 : (∑ i∈Finset.range 32,row00SourceSlice (128+i))=286031451692992 := by
  decide +kernel
private theorem row00Source5 : (∑ i∈Finset.range 32,row00SourceSlice (160+i))=283262607813568 := by
  decide +kernel
private theorem row00Source6 : (∑ i∈Finset.range 32,row00SourceSlice (192+i))=280490072045504 := by
  decide +kernel
private theorem row00Source7 : (∑ i∈Finset.range 32,row00SourceSlice (224+i))=277713844388800 := by
  decide +kernel
private theorem row00Source8 : (∑ i∈Finset.range 32,row00SourceSlice (256+i))=274933924843456 := by
  decide +kernel
private theorem row00Source9 : (∑ i∈Finset.range 32,row00SourceSlice (288+i))=272150313409472 := by
  decide +kernel
private theorem row00Source10 : (∑ i∈Finset.range 32,row00SourceSlice (320+i))=269363010086848 := by
  decide +kernel
private theorem row00Source11 : (∑ i∈Finset.range 32,row00SourceSlice (352+i))=266572014875584 := by
  decide +kernel
private theorem row00Source12 : (∑ i∈Finset.range 32,row00SourceSlice (384+i))=263777327775680 := by
  decide +kernel
private theorem row00Source13 : (∑ i∈Finset.range 32,row00SourceSlice (416+i))=260978948787136 := by
  decide +kernel
private theorem row00Source14 : (∑ i∈Finset.range 32,row00SourceSlice (448+i))=258176877909952 := by
  decide +kernel
private theorem row00Source15 : (∑ i∈Finset.range 32,row00SourceSlice (480+i))=255371115144128 := by
  decide +kernel
private theorem row00Source16 : (∑ i∈Finset.range 32,row00SourceSlice (512+i))=252561660489664 := by
  decide +kernel
private theorem row00Source17 : (∑ i∈Finset.range 32,row00SourceSlice (544+i))=249748513946560 := by
  decide +kernel
private theorem row00Source18 : (∑ i∈Finset.range 32,row00SourceSlice (576+i))=246931675514816 := by
  decide +kernel
private theorem row00Source19 : (∑ i∈Finset.range 32,row00SourceSlice (608+i))=244111145194432 := by
  decide +kernel
private theorem row00Source20 : (∑ i∈Finset.range 32,row00SourceSlice (640+i))=241286922985408 := by
  decide +kernel
private theorem row00Source21 : (∑ i∈Finset.range 32,row00SourceSlice (672+i))=238459008887744 := by
  decide +kernel
private theorem row00Source22 : (∑ i∈Finset.range 32,row00SourceSlice (704+i))=235627402901440 := by
  decide +kernel
private theorem row00Source23 : (∑ i∈Finset.range 32,row00SourceSlice (736+i))=232792752488197 := by
  decide +kernel
private theorem row00Source24 : (∑ i∈Finset.range 7,row00SourceSlice (768+i))=46940424282488 := by
  decide +kernel

private theorem row00Source_count : fastShearCount 1048575 6325879059 774 5122 225335=6409021423257277 := by
  have p0 : (∑ i∈Finset.range 32,row00SourceSlice i)=297069908324288 := by simpa only [Nat.zero_add] using row00Source0
  have p1 : (∑ i∈Finset.range 64,row00SourceSlice i)=591385740323712 := join row00SourceSlice 32 32 297069908324288 294315831999424 p0 row00Source1
  have p2 : (∑ i∈Finset.range 96,row00SourceSlice i)=882943804109632 := join row00SourceSlice 64 32 591385740323712 291558063785920 p1 row00Source2
  have p3 : (∑ i∈Finset.range 128,row00SourceSlice i)=1171740407793408 := join row00SourceSlice 96 32 882943804109632 288796603683776 p2 row00Source3
  have p4 : (∑ i∈Finset.range 160,row00SourceSlice i)=1457771859486400 := join row00SourceSlice 128 32 1171740407793408 286031451692992 p3 row00Source4
  have p5 : (∑ i∈Finset.range 192,row00SourceSlice i)=1741034467299968 := join row00SourceSlice 160 32 1457771859486400 283262607813568 p4 row00Source5
  have p6 : (∑ i∈Finset.range 224,row00SourceSlice i)=2021524539345472 := join row00SourceSlice 192 32 1741034467299968 280490072045504 p5 row00Source6
  have p7 : (∑ i∈Finset.range 256,row00SourceSlice i)=2299238383734272 := join row00SourceSlice 224 32 2021524539345472 277713844388800 p6 row00Source7
  have p8 : (∑ i∈Finset.range 288,row00SourceSlice i)=2574172308577728 := join row00SourceSlice 256 32 2299238383734272 274933924843456 p7 row00Source8
  have p9 : (∑ i∈Finset.range 320,row00SourceSlice i)=2846322621987200 := join row00SourceSlice 288 32 2574172308577728 272150313409472 p8 row00Source9
  have p10 : (∑ i∈Finset.range 352,row00SourceSlice i)=3115685632074048 := join row00SourceSlice 320 32 2846322621987200 269363010086848 p9 row00Source10
  have p11 : (∑ i∈Finset.range 384,row00SourceSlice i)=3382257646949632 := join row00SourceSlice 352 32 3115685632074048 266572014875584 p10 row00Source11
  have p12 : (∑ i∈Finset.range 416,row00SourceSlice i)=3646034974725312 := join row00SourceSlice 384 32 3382257646949632 263777327775680 p11 row00Source12
  have p13 : (∑ i∈Finset.range 448,row00SourceSlice i)=3907013923512448 := join row00SourceSlice 416 32 3646034974725312 260978948787136 p12 row00Source13
  have p14 : (∑ i∈Finset.range 480,row00SourceSlice i)=4165190801422400 := join row00SourceSlice 448 32 3907013923512448 258176877909952 p13 row00Source14
  have p15 : (∑ i∈Finset.range 512,row00SourceSlice i)=4420561916566528 := join row00SourceSlice 480 32 4165190801422400 255371115144128 p14 row00Source15
  have p16 : (∑ i∈Finset.range 544,row00SourceSlice i)=4673123577056192 := join row00SourceSlice 512 32 4420561916566528 252561660489664 p15 row00Source16
  have p17 : (∑ i∈Finset.range 576,row00SourceSlice i)=4922872091002752 := join row00SourceSlice 544 32 4673123577056192 249748513946560 p16 row00Source17
  have p18 : (∑ i∈Finset.range 608,row00SourceSlice i)=5169803766517568 := join row00SourceSlice 576 32 4922872091002752 246931675514816 p17 row00Source18
  have p19 : (∑ i∈Finset.range 640,row00SourceSlice i)=5413914911712000 := join row00SourceSlice 608 32 5169803766517568 244111145194432 p18 row00Source19
  have p20 : (∑ i∈Finset.range 672,row00SourceSlice i)=5655201834697408 := join row00SourceSlice 640 32 5413914911712000 241286922985408 p19 row00Source20
  have p21 : (∑ i∈Finset.range 704,row00SourceSlice i)=5893660843585152 := join row00SourceSlice 672 32 5655201834697408 238459008887744 p20 row00Source21
  have p22 : (∑ i∈Finset.range 736,row00SourceSlice i)=6129288246486592 := join row00SourceSlice 704 32 5893660843585152 235627402901440 p21 row00Source22
  have p23 : (∑ i∈Finset.range 768,row00SourceSlice i)=6362080998974789 := join row00SourceSlice 736 32 6129288246486592 232792752488197 p22 row00Source23
  have p24 : (∑ i∈Finset.range 775,row00SourceSlice i)=6409021423257277 := join row00SourceSlice 768 7 6362080998974789 46940424282488 p23 row00Source24
  exact p24

private def row00CofactorSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityShear 1048575 6320369059 773 5118 225335 k r

private theorem row00Cofactor0 : (∑ i∈Finset.range 32,row00CofactorSlice (0+i))=296558431820224 := by
  decide +kernel
private theorem row00Cofactor1 : (∑ i∈Finset.range 32,row00CofactorSlice (32+i))=293806502974912 := by
  decide +kernel
private theorem row00Cofactor2 : (∑ i∈Finset.range 32,row00CofactorSlice (64+i))=291050882240960 := by
  decide +kernel
private theorem row00Cofactor3 : (∑ i∈Finset.range 32,row00CofactorSlice (96+i))=288291569618368 := by
  decide +kernel
private theorem row00Cofactor4 : (∑ i∈Finset.range 32,row00CofactorSlice (128+i))=285528565107136 := by
  decide +kernel
private theorem row00Cofactor5 : (∑ i∈Finset.range 32,row00CofactorSlice (160+i))=282761868707264 := by
  decide +kernel
private theorem row00Cofactor6 : (∑ i∈Finset.range 32,row00CofactorSlice (192+i))=279991480418752 := by
  decide +kernel
private theorem row00Cofactor7 : (∑ i∈Finset.range 32,row00CofactorSlice (224+i))=277217400241600 := by
  decide +kernel
private theorem row00Cofactor8 : (∑ i∈Finset.range 32,row00CofactorSlice (256+i))=274439628175808 := by
  decide +kernel
private theorem row00Cofactor9 : (∑ i∈Finset.range 32,row00CofactorSlice (288+i))=271658164221376 := by
  decide +kernel
private theorem row00Cofactor10 : (∑ i∈Finset.range 32,row00CofactorSlice (320+i))=268873008378304 := by
  decide +kernel
private theorem row00Cofactor11 : (∑ i∈Finset.range 32,row00CofactorSlice (352+i))=266084160646592 := by
  decide +kernel
private theorem row00Cofactor12 : (∑ i∈Finset.range 32,row00CofactorSlice (384+i))=263291621026240 := by
  decide +kernel
private theorem row00Cofactor13 : (∑ i∈Finset.range 32,row00CofactorSlice (416+i))=260495389517248 := by
  decide +kernel
private theorem row00Cofactor14 : (∑ i∈Finset.range 32,row00CofactorSlice (448+i))=257695466119616 := by
  decide +kernel
private theorem row00Cofactor15 : (∑ i∈Finset.range 32,row00CofactorSlice (480+i))=254891850833344 := by
  decide +kernel
private theorem row00Cofactor16 : (∑ i∈Finset.range 32,row00CofactorSlice (512+i))=252084543658432 := by
  decide +kernel
private theorem row00Cofactor17 : (∑ i∈Finset.range 32,row00CofactorSlice (544+i))=249273544594880 := by
  decide +kernel
private theorem row00Cofactor18 : (∑ i∈Finset.range 32,row00CofactorSlice (576+i))=246458853642688 := by
  decide +kernel
private theorem row00Cofactor19 : (∑ i∈Finset.range 32,row00CofactorSlice (608+i))=243640470801856 := by
  decide +kernel
private theorem row00Cofactor20 : (∑ i∈Finset.range 32,row00CofactorSlice (640+i))=240818396072384 := by
  decide +kernel
private theorem row00Cofactor21 : (∑ i∈Finset.range 32,row00CofactorSlice (672+i))=237992629454272 := by
  decide +kernel
private theorem row00Cofactor22 : (∑ i∈Finset.range 32,row00CofactorSlice (704+i))=235163170947520 := by
  decide +kernel
private theorem row00Cofactor23 : (∑ i∈Finset.range 32,row00CofactorSlice (736+i))=232330784264583 := by
  decide +kernel
private theorem row00Cofactor24 : (∑ i∈Finset.range 6,row00CofactorSlice (768+i))=39647333199286 := by
  decide +kernel

private theorem row00Cofactor_count : fastShearCount 1048575 6320369059 773 5118 225335=6390045716683645 := by
  have p0 : (∑ i∈Finset.range 32,row00CofactorSlice i)=296558431820224 := by simpa only [Nat.zero_add] using row00Cofactor0
  have p1 : (∑ i∈Finset.range 64,row00CofactorSlice i)=590364934795136 := join row00CofactorSlice 32 32 296558431820224 293806502974912 p0 row00Cofactor1
  have p2 : (∑ i∈Finset.range 96,row00CofactorSlice i)=881415817036096 := join row00CofactorSlice 64 32 590364934795136 291050882240960 p1 row00Cofactor2
  have p3 : (∑ i∈Finset.range 128,row00CofactorSlice i)=1169707386654464 := join row00CofactorSlice 96 32 881415817036096 288291569618368 p2 row00Cofactor3
  have p4 : (∑ i∈Finset.range 160,row00CofactorSlice i)=1455235951761600 := join row00CofactorSlice 128 32 1169707386654464 285528565107136 p3 row00Cofactor4
  have p5 : (∑ i∈Finset.range 192,row00CofactorSlice i)=1737997820468864 := join row00CofactorSlice 160 32 1455235951761600 282761868707264 p4 row00Cofactor5
  have p6 : (∑ i∈Finset.range 224,row00CofactorSlice i)=2017989300887616 := join row00CofactorSlice 192 32 1737997820468864 279991480418752 p5 row00Cofactor6
  have p7 : (∑ i∈Finset.range 256,row00CofactorSlice i)=2295206701129216 := join row00CofactorSlice 224 32 2017989300887616 277217400241600 p6 row00Cofactor7
  have p8 : (∑ i∈Finset.range 288,row00CofactorSlice i)=2569646329305024 := join row00CofactorSlice 256 32 2295206701129216 274439628175808 p7 row00Cofactor8
  have p9 : (∑ i∈Finset.range 320,row00CofactorSlice i)=2841304493526400 := join row00CofactorSlice 288 32 2569646329305024 271658164221376 p8 row00Cofactor9
  have p10 : (∑ i∈Finset.range 352,row00CofactorSlice i)=3110177501904704 := join row00CofactorSlice 320 32 2841304493526400 268873008378304 p9 row00Cofactor10
  have p11 : (∑ i∈Finset.range 384,row00CofactorSlice i)=3376261662551296 := join row00CofactorSlice 352 32 3110177501904704 266084160646592 p10 row00Cofactor11
  have p12 : (∑ i∈Finset.range 416,row00CofactorSlice i)=3639553283577536 := join row00CofactorSlice 384 32 3376261662551296 263291621026240 p11 row00Cofactor12
  have p13 : (∑ i∈Finset.range 448,row00CofactorSlice i)=3900048673094784 := join row00CofactorSlice 416 32 3639553283577536 260495389517248 p12 row00Cofactor13
  have p14 : (∑ i∈Finset.range 480,row00CofactorSlice i)=4157744139214400 := join row00CofactorSlice 448 32 3900048673094784 257695466119616 p13 row00Cofactor14
  have p15 : (∑ i∈Finset.range 512,row00CofactorSlice i)=4412635990047744 := join row00CofactorSlice 480 32 4157744139214400 254891850833344 p14 row00Cofactor15
  have p16 : (∑ i∈Finset.range 544,row00CofactorSlice i)=4664720533706176 := join row00CofactorSlice 512 32 4412635990047744 252084543658432 p15 row00Cofactor16
  have p17 : (∑ i∈Finset.range 576,row00CofactorSlice i)=4913994078301056 := join row00CofactorSlice 544 32 4664720533706176 249273544594880 p16 row00Cofactor17
  have p18 : (∑ i∈Finset.range 608,row00CofactorSlice i)=5160452931943744 := join row00CofactorSlice 576 32 4913994078301056 246458853642688 p17 row00Cofactor18
  have p19 : (∑ i∈Finset.range 640,row00CofactorSlice i)=5404093402745600 := join row00CofactorSlice 608 32 5160452931943744 243640470801856 p18 row00Cofactor19
  have p20 : (∑ i∈Finset.range 672,row00CofactorSlice i)=5644911798817984 := join row00CofactorSlice 640 32 5404093402745600 240818396072384 p19 row00Cofactor20
  have p21 : (∑ i∈Finset.range 704,row00CofactorSlice i)=5882904428272256 := join row00CofactorSlice 672 32 5644911798817984 237992629454272 p20 row00Cofactor21
  have p22 : (∑ i∈Finset.range 736,row00CofactorSlice i)=6118067599219776 := join row00CofactorSlice 704 32 5882904428272256 235163170947520 p21 row00Cofactor22
  have p23 : (∑ i∈Finset.range 768,row00CofactorSlice i)=6350398383484359 := join row00CofactorSlice 736 32 6118067599219776 232330784264583 p22 row00Cofactor23
  have p24 : (∑ i∈Finset.range 774,row00CofactorSlice i)=6390045716683645 := join row00CofactorSlice 768 6 6350398383484359 39647333199286 p23 row00Cofactor24
  exact p24

private def plan0 : ExteriorPlan := ⟨2000,774,256,7,235,5122⟩

private theorem row00_endpoint : plan0.numeric 1048575 5510000 1482269 2097152 181106 7492 225335 := by
  unfold ExteriorPlan.numeric
  dsimp only
  rw [show plan0.weight 1482269 2097152 181106 7492=6325879059 by decide,
    show 6325879059-5510000=6320369059 by decide,
    show plan0.s=774 by rfl, show plan0.J=5122 by rfl,
    show 774-1=773 by decide, show 5122-4=5118 by decide]
  rw [fastShearCount_eq _ _ _ _ _ (by decide),fastShearCount_eq _ _ _ _ _ (by decide),
    row00Source_count,row00Cofactor_count]
  simp only [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private def row01SourceSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityShear 1048575 6330000827 774 5122 231305 k r

private theorem row01Source0 : (∑ i∈Finset.range 32,row01SourceSlice (0+i))=297407745117552 := by
  decide +kernel
private theorem row01Source1 : (∑ i∈Finset.range 32,row01SourceSlice (32+i))=294653570980208 := by
  decide +kernel
private theorem row01Source2 : (∑ i∈Finset.range 32,row01SourceSlice (64+i))=291895607141744 := by
  decide +kernel
private theorem row01Source3 : (∑ i∈Finset.range 32,row01SourceSlice (96+i))=289133853602160 := by
  decide +kernel
private theorem row01Source4 : (∑ i∈Finset.range 32,row01SourceSlice (128+i))=286368310361456 := by
  decide +kernel
private theorem row01Source5 : (∑ i∈Finset.range 32,row01SourceSlice (160+i))=283598977419632 := by
  decide +kernel
private theorem row01Source6 : (∑ i∈Finset.range 32,row01SourceSlice (192+i))=280825854776688 := by
  decide +kernel
private theorem row01Source7 : (∑ i∈Finset.range 32,row01SourceSlice (224+i))=278048942432624 := by
  decide +kernel
private theorem row01Source8 : (∑ i∈Finset.range 32,row01SourceSlice (256+i))=275268240387440 := by
  decide +kernel
private theorem row01Source9 : (∑ i∈Finset.range 32,row01SourceSlice (288+i))=272483748641136 := by
  decide +kernel
private theorem row01Source10 : (∑ i∈Finset.range 32,row01SourceSlice (320+i))=269695467193712 := by
  decide +kernel
private theorem row01Source11 : (∑ i∈Finset.range 32,row01SourceSlice (352+i))=266903396045168 := by
  decide +kernel
private theorem row01Source12 : (∑ i∈Finset.range 32,row01SourceSlice (384+i))=264107535195504 := by
  decide +kernel
private theorem row01Source13 : (∑ i∈Finset.range 32,row01SourceSlice (416+i))=261307884644720 := by
  decide +kernel
private theorem row01Source14 : (∑ i∈Finset.range 32,row01SourceSlice (448+i))=258504444392816 := by
  decide +kernel
private theorem row01Source15 : (∑ i∈Finset.range 32,row01SourceSlice (480+i))=255697214439792 := by
  decide +kernel
private theorem row01Source16 : (∑ i∈Finset.range 32,row01SourceSlice (512+i))=252886194785648 := by
  decide +kernel
private theorem row01Source17 : (∑ i∈Finset.range 32,row01SourceSlice (544+i))=250071385430384 := by
  decide +kernel
private theorem row01Source18 : (∑ i∈Finset.range 32,row01SourceSlice (576+i))=247252786374000 := by
  decide +kernel
private theorem row01Source19 : (∑ i∈Finset.range 32,row01SourceSlice (608+i))=244430397616496 := by
  decide +kernel
private theorem row01Source20 : (∑ i∈Finset.range 32,row01SourceSlice (640+i))=241604219157872 := by
  decide +kernel
private theorem row01Source21 : (∑ i∈Finset.range 32,row01SourceSlice (672+i))=238774250998128 := by
  decide +kernel
private theorem row01Source22 : (∑ i∈Finset.range 32,row01SourceSlice (704+i))=235940493137264 := by
  decide +kernel
private theorem row01Source23 : (∑ i∈Finset.range 32,row01SourceSlice (736+i))=233103626344532 := by
  decide +kernel
private theorem row01Source24 : (∑ i∈Finset.range 7,row01SourceSlice (768+i))=47003309956660 := by
  decide +kernel

private theorem row01Source_count : fastShearCount 1048575 6330000827 774 5122 231305=6416967456573336 := by
  have p0 : (∑ i∈Finset.range 32,row01SourceSlice i)=297407745117552 := by simpa only [Nat.zero_add] using row01Source0
  have p1 : (∑ i∈Finset.range 64,row01SourceSlice i)=592061316097760 := join row01SourceSlice 32 32 297407745117552 294653570980208 p0 row01Source1
  have p2 : (∑ i∈Finset.range 96,row01SourceSlice i)=883956923239504 := join row01SourceSlice 64 32 592061316097760 291895607141744 p1 row01Source2
  have p3 : (∑ i∈Finset.range 128,row01SourceSlice i)=1173090776841664 := join row01SourceSlice 96 32 883956923239504 289133853602160 p2 row01Source3
  have p4 : (∑ i∈Finset.range 160,row01SourceSlice i)=1459459087203120 := join row01SourceSlice 128 32 1173090776841664 286368310361456 p3 row01Source4
  have p5 : (∑ i∈Finset.range 192,row01SourceSlice i)=1743058064622752 := join row01SourceSlice 160 32 1459459087203120 283598977419632 p4 row01Source5
  have p6 : (∑ i∈Finset.range 224,row01SourceSlice i)=2023883919399440 := join row01SourceSlice 192 32 1743058064622752 280825854776688 p5 row01Source6
  have p7 : (∑ i∈Finset.range 256,row01SourceSlice i)=2301932861832064 := join row01SourceSlice 224 32 2023883919399440 278048942432624 p6 row01Source7
  have p8 : (∑ i∈Finset.range 288,row01SourceSlice i)=2577201102219504 := join row01SourceSlice 256 32 2301932861832064 275268240387440 p7 row01Source8
  have p9 : (∑ i∈Finset.range 320,row01SourceSlice i)=2849684850860640 := join row01SourceSlice 288 32 2577201102219504 272483748641136 p8 row01Source9
  have p10 : (∑ i∈Finset.range 352,row01SourceSlice i)=3119380318054352 := join row01SourceSlice 320 32 2849684850860640 269695467193712 p9 row01Source10
  have p11 : (∑ i∈Finset.range 384,row01SourceSlice i)=3386283714099520 := join row01SourceSlice 352 32 3119380318054352 266903396045168 p10 row01Source11
  have p12 : (∑ i∈Finset.range 416,row01SourceSlice i)=3650391249295024 := join row01SourceSlice 384 32 3386283714099520 264107535195504 p11 row01Source12
  have p13 : (∑ i∈Finset.range 448,row01SourceSlice i)=3911699133939744 := join row01SourceSlice 416 32 3650391249295024 261307884644720 p12 row01Source13
  have p14 : (∑ i∈Finset.range 480,row01SourceSlice i)=4170203578332560 := join row01SourceSlice 448 32 3911699133939744 258504444392816 p13 row01Source14
  have p15 : (∑ i∈Finset.range 512,row01SourceSlice i)=4425900792772352 := join row01SourceSlice 480 32 4170203578332560 255697214439792 p14 row01Source15
  have p16 : (∑ i∈Finset.range 544,row01SourceSlice i)=4678786987558000 := join row01SourceSlice 512 32 4425900792772352 252886194785648 p15 row01Source16
  have p17 : (∑ i∈Finset.range 576,row01SourceSlice i)=4928858372988384 := join row01SourceSlice 544 32 4678786987558000 250071385430384 p16 row01Source17
  have p18 : (∑ i∈Finset.range 608,row01SourceSlice i)=5176111159362384 := join row01SourceSlice 576 32 4928858372988384 247252786374000 p17 row01Source18
  have p19 : (∑ i∈Finset.range 640,row01SourceSlice i)=5420541556978880 := join row01SourceSlice 608 32 5176111159362384 244430397616496 p18 row01Source19
  have p20 : (∑ i∈Finset.range 672,row01SourceSlice i)=5662145776136752 := join row01SourceSlice 640 32 5420541556978880 241604219157872 p19 row01Source20
  have p21 : (∑ i∈Finset.range 704,row01SourceSlice i)=5900920027134880 := join row01SourceSlice 672 32 5662145776136752 238774250998128 p20 row01Source21
  have p22 : (∑ i∈Finset.range 736,row01SourceSlice i)=6136860520272144 := join row01SourceSlice 704 32 5900920027134880 235940493137264 p21 row01Source22
  have p23 : (∑ i∈Finset.range 768,row01SourceSlice i)=6369964146616676 := join row01SourceSlice 736 32 6136860520272144 233103626344532 p22 row01Source23
  have p24 : (∑ i∈Finset.range 775,row01SourceSlice i)=6416967456573336 := join row01SourceSlice 768 7 6369964146616676 47003309956660 p23 row01Source24
  exact p24

private def row01CofactorSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityShear 1048575 6324490827 773 5118 231305 k r

private theorem row01Cofactor0 : (∑ i∈Finset.range 32,row01CofactorSlice (0+i))=296896004820336 := by
  decide +kernel
private theorem row01Cofactor1 : (∑ i∈Finset.range 32,row01CofactorSlice (32+i))=294143978162544 := by
  decide +kernel
private theorem row01Cofactor2 : (∑ i∈Finset.range 32,row01CofactorSlice (64+i))=291388161803632 := by
  decide +kernel
private theorem row01Cofactor3 : (∑ i∈Finset.range 32,row01CofactorSlice (96+i))=288628555743600 := by
  decide +kernel
private theorem row01Cofactor4 : (∑ i∈Finset.range 32,row01CofactorSlice (128+i))=285865159982448 := by
  decide +kernel
private theorem row01Cofactor5 : (∑ i∈Finset.range 32,row01CofactorSlice (160+i))=283097974520176 := by
  decide +kernel
private theorem row01Cofactor6 : (∑ i∈Finset.range 32,row01CofactorSlice (192+i))=280326999356784 := by
  decide +kernel
private theorem row01Cofactor7 : (∑ i∈Finset.range 32,row01CofactorSlice (224+i))=277552234492272 := by
  decide +kernel
private theorem row01Cofactor8 : (∑ i∈Finset.range 32,row01CofactorSlice (256+i))=274773679926640 := by
  decide +kernel
private theorem row01Cofactor9 : (∑ i∈Finset.range 32,row01CofactorSlice (288+i))=271991335659888 := by
  decide +kernel
private theorem row01Cofactor10 : (∑ i∈Finset.range 32,row01CofactorSlice (320+i))=269205201692016 := by
  decide +kernel
private theorem row01Cofactor11 : (∑ i∈Finset.range 32,row01CofactorSlice (352+i))=266415278023024 := by
  decide +kernel
private theorem row01Cofactor12 : (∑ i∈Finset.range 32,row01CofactorSlice (384+i))=263621564652912 := by
  decide +kernel
private theorem row01Cofactor13 : (∑ i∈Finset.range 32,row01CofactorSlice (416+i))=260824061581680 := by
  decide +kernel
private theorem row01Cofactor14 : (∑ i∈Finset.range 32,row01CofactorSlice (448+i))=258022768809328 := by
  decide +kernel
private theorem row01Cofactor15 : (∑ i∈Finset.range 32,row01CofactorSlice (480+i))=255217686335856 := by
  decide +kernel
private theorem row01Cofactor16 : (∑ i∈Finset.range 32,row01CofactorSlice (512+i))=252408814161264 := by
  decide +kernel
private theorem row01Cofactor17 : (∑ i∈Finset.range 32,row01CofactorSlice (544+i))=249596152285552 := by
  decide +kernel
private theorem row01Cofactor18 : (∑ i∈Finset.range 32,row01CofactorSlice (576+i))=246779700708720 := by
  decide +kernel
private theorem row01Cofactor19 : (∑ i∈Finset.range 32,row01CofactorSlice (608+i))=243959459430768 := by
  decide +kernel
private theorem row01Cofactor20 : (∑ i∈Finset.range 32,row01CofactorSlice (640+i))=241135428451696 := by
  decide +kernel
private theorem row01Cofactor21 : (∑ i∈Finset.range 32,row01CofactorSlice (672+i))=238307607771504 := by
  decide +kernel
private theorem row01Cofactor22 : (∑ i∈Finset.range 32,row01CofactorSlice (704+i))=235475997390192 := by
  decide +kernel
private theorem row01Cofactor23 : (∑ i∈Finset.range 32,row01CofactorSlice (736+i))=232641397650505 := by
  decide +kernel
private theorem row01Cofactor24 : (∑ i∈Finset.range 6,row01CofactorSlice (768+i))=39700505489164 := by
  decide +kernel

private theorem row01Cofactor_count : fastShearCount 1048575 6324490827 773 5118 231305=6397975708902501 := by
  have p0 : (∑ i∈Finset.range 32,row01CofactorSlice i)=296896004820336 := by simpa only [Nat.zero_add] using row01Cofactor0
  have p1 : (∑ i∈Finset.range 64,row01CofactorSlice i)=591039982982880 := join row01CofactorSlice 32 32 296896004820336 294143978162544 p0 row01Cofactor1
  have p2 : (∑ i∈Finset.range 96,row01CofactorSlice i)=882428144786512 := join row01CofactorSlice 64 32 591039982982880 291388161803632 p1 row01Cofactor2
  have p3 : (∑ i∈Finset.range 128,row01CofactorSlice i)=1171056700530112 := join row01CofactorSlice 96 32 882428144786512 288628555743600 p2 row01Cofactor3
  have p4 : (∑ i∈Finset.range 160,row01CofactorSlice i)=1456921860512560 := join row01CofactorSlice 128 32 1171056700530112 285865159982448 p3 row01Cofactor4
  have p5 : (∑ i∈Finset.range 192,row01CofactorSlice i)=1740019835032736 := join row01CofactorSlice 160 32 1456921860512560 283097974520176 p4 row01Cofactor5
  have p6 : (∑ i∈Finset.range 224,row01CofactorSlice i)=2020346834389520 := join row01CofactorSlice 192 32 1740019835032736 280326999356784 p5 row01Cofactor6
  have p7 : (∑ i∈Finset.range 256,row01CofactorSlice i)=2297899068881792 := join row01CofactorSlice 224 32 2020346834389520 277552234492272 p6 row01Cofactor7
  have p8 : (∑ i∈Finset.range 288,row01CofactorSlice i)=2572672748808432 := join row01CofactorSlice 256 32 2297899068881792 274773679926640 p7 row01Cofactor8
  have p9 : (∑ i∈Finset.range 320,row01CofactorSlice i)=2844664084468320 := join row01CofactorSlice 288 32 2572672748808432 271991335659888 p8 row01Cofactor9
  have p10 : (∑ i∈Finset.range 352,row01CofactorSlice i)=3113869286160336 := join row01CofactorSlice 320 32 2844664084468320 269205201692016 p9 row01Cofactor10
  have p11 : (∑ i∈Finset.range 384,row01CofactorSlice i)=3380284564183360 := join row01CofactorSlice 352 32 3113869286160336 266415278023024 p10 row01Cofactor11
  have p12 : (∑ i∈Finset.range 416,row01CofactorSlice i)=3643906128836272 := join row01CofactorSlice 384 32 3380284564183360 263621564652912 p11 row01Cofactor12
  have p13 : (∑ i∈Finset.range 448,row01CofactorSlice i)=3904730190417952 := join row01CofactorSlice 416 32 3643906128836272 260824061581680 p12 row01Cofactor13
  have p14 : (∑ i∈Finset.range 480,row01CofactorSlice i)=4162752959227280 := join row01CofactorSlice 448 32 3904730190417952 258022768809328 p13 row01Cofactor14
  have p15 : (∑ i∈Finset.range 512,row01CofactorSlice i)=4417970645563136 := join row01CofactorSlice 480 32 4162752959227280 255217686335856 p14 row01Cofactor15
  have p16 : (∑ i∈Finset.range 544,row01CofactorSlice i)=4670379459724400 := join row01CofactorSlice 512 32 4417970645563136 252408814161264 p15 row01Cofactor16
  have p17 : (∑ i∈Finset.range 576,row01CofactorSlice i)=4919975612009952 := join row01CofactorSlice 544 32 4670379459724400 249596152285552 p16 row01Cofactor17
  have p18 : (∑ i∈Finset.range 608,row01CofactorSlice i)=5166755312718672 := join row01CofactorSlice 576 32 4919975612009952 246779700708720 p17 row01Cofactor18
  have p19 : (∑ i∈Finset.range 640,row01CofactorSlice i)=5410714772149440 := join row01CofactorSlice 608 32 5166755312718672 243959459430768 p18 row01Cofactor19
  have p20 : (∑ i∈Finset.range 672,row01CofactorSlice i)=5651850200601136 := join row01CofactorSlice 640 32 5410714772149440 241135428451696 p19 row01Cofactor20
  have p21 : (∑ i∈Finset.range 704,row01CofactorSlice i)=5890157808372640 := join row01CofactorSlice 672 32 5651850200601136 238307607771504 p20 row01Cofactor21
  have p22 : (∑ i∈Finset.range 736,row01CofactorSlice i)=6125633805762832 := join row01CofactorSlice 704 32 5890157808372640 235475997390192 p21 row01Cofactor22
  have p23 : (∑ i∈Finset.range 768,row01CofactorSlice i)=6358275203413337 := join row01CofactorSlice 736 32 6125633805762832 232641397650505 p22 row01Cofactor23
  have p24 : (∑ i∈Finset.range 774,row01CofactorSlice i)=6397975708902501 := join row01CofactorSlice 768 6 6358275203413337 39700505489164 p23 row01Cofactor24
  exact p24

private def plan1 : ExteriorPlan := ⟨2000,774,256,7,235,5122⟩

private theorem row01_endpoint : plan1.numeric 1048575 5510000 1482269 2097152 190062 7684 231305 := by
  unfold ExteriorPlan.numeric
  dsimp only
  rw [show plan1.weight 1482269 2097152 190062 7684=6330000827 by decide,
    show 6330000827-5510000=6324490827 by decide,
    show plan1.s=774 by rfl, show plan1.J=5122 by rfl,
    show 774-1=773 by decide, show 5122-4=5118 by decide]
  rw [fastShearCount_eq _ _ _ _ _ (by decide),fastShearCount_eq _ _ _ _ _ (by decide),
    row01Source_count,row01Cofactor_count]
  simp only [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private def row02SourceSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityShear 1048575 6334123949 774 5122 234290 k r

private theorem row02Source0 : (∑ i∈Finset.range 32,row02SourceSlice (0+i))=297745701038560 := by
  decide +kernel
private theorem row02Source1 : (∑ i∈Finset.range 32,row02SourceSlice (32+i))=294991477994976 := by
  decide +kernel
private theorem row02Source2 : (∑ i∈Finset.range 32,row02SourceSlice (64+i))=292233416344032 := by
  decide +kernel
private theorem row02Source3 : (∑ i∈Finset.range 32,row02SourceSlice (96+i))=289471516085728 := by
  decide +kernel
private theorem row02Source4 : (∑ i∈Finset.range 32,row02SourceSlice (128+i))=286705777220064 := by
  decide +kernel
private theorem row02Source5 : (∑ i∈Finset.range 32,row02SourceSlice (160+i))=283936199747040 := by
  decide +kernel
private theorem row02Source6 : (∑ i∈Finset.range 32,row02SourceSlice (192+i))=281162783666656 := by
  decide +kernel
private theorem row02Source7 : (∑ i∈Finset.range 32,row02SourceSlice (224+i))=278385528978912 := by
  decide +kernel
private theorem row02Source8 : (∑ i∈Finset.range 32,row02SourceSlice (256+i))=275604435683808 := by
  decide +kernel
private theorem row02Source9 : (∑ i∈Finset.range 32,row02SourceSlice (288+i))=272819503781344 := by
  decide +kernel
private theorem row02Source10 : (∑ i∈Finset.range 32,row02SourceSlice (320+i))=270030733271520 := by
  decide +kernel
private theorem row02Source11 : (∑ i∈Finset.range 32,row02SourceSlice (352+i))=267238124154336 := by
  decide +kernel
private theorem row02Source12 : (∑ i∈Finset.range 32,row02SourceSlice (384+i))=264441676429792 := by
  decide +kernel
private theorem row02Source13 : (∑ i∈Finset.range 32,row02SourceSlice (416+i))=261641390097888 := by
  decide +kernel
private theorem row02Source14 : (∑ i∈Finset.range 32,row02SourceSlice (448+i))=258837265158624 := by
  decide +kernel
private theorem row02Source15 : (∑ i∈Finset.range 32,row02SourceSlice (480+i))=256029301612000 := by
  decide +kernel
private theorem row02Source16 : (∑ i∈Finset.range 32,row02SourceSlice (512+i))=253217499458016 := by
  decide +kernel
private theorem row02Source17 : (∑ i∈Finset.range 32,row02SourceSlice (544+i))=250401858696672 := by
  decide +kernel
private theorem row02Source18 : (∑ i∈Finset.range 32,row02SourceSlice (576+i))=247582379327968 := by
  decide +kernel
private theorem row02Source19 : (∑ i∈Finset.range 32,row02SourceSlice (608+i))=244759061351904 := by
  decide +kernel
private theorem row02Source20 : (∑ i∈Finset.range 32,row02SourceSlice (640+i))=241931904768480 := by
  decide +kernel
private theorem row02Source21 : (∑ i∈Finset.range 32,row02SourceSlice (672+i))=239100909577696 := by
  decide +kernel
private theorem row02Source22 : (∑ i∈Finset.range 32,row02SourceSlice (704+i))=236266075779552 := by
  decide +kernel
private theorem row02Source23 : (∑ i∈Finset.range 32,row02SourceSlice (736+i))=233427935049012 := by
  decide +kernel
private theorem row02Source24 : (∑ i∈Finset.range 7,row02SourceSlice (768+i))=47068946749423 := by
  decide +kernel

private theorem row02Source_count : fastShearCount 1048575 6334123949 774 5122 234290=6425031402024003 := by
  have p0 : (∑ i∈Finset.range 32,row02SourceSlice i)=297745701038560 := by simpa only [Nat.zero_add] using row02Source0
  have p1 : (∑ i∈Finset.range 64,row02SourceSlice i)=592737179033536 := join row02SourceSlice 32 32 297745701038560 294991477994976 p0 row02Source1
  have p2 : (∑ i∈Finset.range 96,row02SourceSlice i)=884970595377568 := join row02SourceSlice 64 32 592737179033536 292233416344032 p1 row02Source2
  have p3 : (∑ i∈Finset.range 128,row02SourceSlice i)=1174442111463296 := join row02SourceSlice 96 32 884970595377568 289471516085728 p2 row02Source3
  have p4 : (∑ i∈Finset.range 160,row02SourceSlice i)=1461147888683360 := join row02SourceSlice 128 32 1174442111463296 286705777220064 p3 row02Source4
  have p5 : (∑ i∈Finset.range 192,row02SourceSlice i)=1745084088430400 := join row02SourceSlice 160 32 1461147888683360 283936199747040 p4 row02Source5
  have p6 : (∑ i∈Finset.range 224,row02SourceSlice i)=2026246872097056 := join row02SourceSlice 192 32 1745084088430400 281162783666656 p5 row02Source6
  have p7 : (∑ i∈Finset.range 256,row02SourceSlice i)=2304632401075968 := join row02SourceSlice 224 32 2026246872097056 278385528978912 p6 row02Source7
  have p8 : (∑ i∈Finset.range 288,row02SourceSlice i)=2580236836759776 := join row02SourceSlice 256 32 2304632401075968 275604435683808 p7 row02Source8
  have p9 : (∑ i∈Finset.range 320,row02SourceSlice i)=2853056340541120 := join row02SourceSlice 288 32 2580236836759776 272819503781344 p8 row02Source9
  have p10 : (∑ i∈Finset.range 352,row02SourceSlice i)=3123087073812640 := join row02SourceSlice 320 32 2853056340541120 270030733271520 p9 row02Source10
  have p11 : (∑ i∈Finset.range 384,row02SourceSlice i)=3390325197966976 := join row02SourceSlice 352 32 3123087073812640 267238124154336 p10 row02Source11
  have p12 : (∑ i∈Finset.range 416,row02SourceSlice i)=3654766874396768 := join row02SourceSlice 384 32 3390325197966976 264441676429792 p11 row02Source12
  have p13 : (∑ i∈Finset.range 448,row02SourceSlice i)=3916408264494656 := join row02SourceSlice 416 32 3654766874396768 261641390097888 p12 row02Source13
  have p14 : (∑ i∈Finset.range 480,row02SourceSlice i)=4175245529653280 := join row02SourceSlice 448 32 3916408264494656 258837265158624 p13 row02Source14
  have p15 : (∑ i∈Finset.range 512,row02SourceSlice i)=4431274831265280 := join row02SourceSlice 480 32 4175245529653280 256029301612000 p14 row02Source15
  have p16 : (∑ i∈Finset.range 544,row02SourceSlice i)=4684492330723296 := join row02SourceSlice 512 32 4431274831265280 253217499458016 p15 row02Source16
  have p17 : (∑ i∈Finset.range 576,row02SourceSlice i)=4934894189419968 := join row02SourceSlice 544 32 4684492330723296 250401858696672 p16 row02Source17
  have p18 : (∑ i∈Finset.range 608,row02SourceSlice i)=5182476568747936 := join row02SourceSlice 576 32 4934894189419968 247582379327968 p17 row02Source18
  have p19 : (∑ i∈Finset.range 640,row02SourceSlice i)=5427235630099840 := join row02SourceSlice 608 32 5182476568747936 244759061351904 p18 row02Source19
  have p20 : (∑ i∈Finset.range 672,row02SourceSlice i)=5669167534868320 := join row02SourceSlice 640 32 5427235630099840 241931904768480 p19 row02Source20
  have p21 : (∑ i∈Finset.range 704,row02SourceSlice i)=5908268444446016 := join row02SourceSlice 672 32 5669167534868320 239100909577696 p20 row02Source21
  have p22 : (∑ i∈Finset.range 736,row02SourceSlice i)=6144534520225568 := join row02SourceSlice 704 32 5908268444446016 236266075779552 p21 row02Source22
  have p23 : (∑ i∈Finset.range 768,row02SourceSlice i)=6377962455274580 := join row02SourceSlice 736 32 6144534520225568 233427935049012 p22 row02Source23
  have p24 : (∑ i∈Finset.range 775,row02SourceSlice i)=6425031402024003 := join row02SourceSlice 768 7 6377962455274580 47068946749423 p23 row02Source24
  exact p24

private def row02CofactorSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityShear 1048575 6328613949 773 5118 234290 k r

private theorem row02Cofactor0 : (∑ i∈Finset.range 32,row02CofactorSlice (0+i))=297233696861536 := by
  decide +kernel
private theorem row02Cofactor1 : (∑ i∈Finset.range 32,row02CofactorSlice (32+i))=294481621297504 := by
  decide +kernel
private theorem row02Cofactor2 : (∑ i∈Finset.range 32,row02CofactorSlice (64+i))=291725707126112 := by
  decide +kernel
private theorem row02Cofactor3 : (∑ i∈Finset.range 32,row02CofactorSlice (96+i))=288965954347360 := by
  decide +kernel
private theorem row02Cofactor4 : (∑ i∈Finset.range 32,row02CofactorSlice (128+i))=286202362961248 := by
  decide +kernel
private theorem row02Cofactor5 : (∑ i∈Finset.range 32,row02CofactorSlice (160+i))=283434932967776 := by
  decide +kernel
private theorem row02Cofactor6 : (∑ i∈Finset.range 32,row02CofactorSlice (192+i))=280663664366944 := by
  decide +kernel
private theorem row02Cofactor7 : (∑ i∈Finset.range 32,row02CofactorSlice (224+i))=277888557158752 := by
  decide +kernel
private theorem row02Cofactor8 : (∑ i∈Finset.range 32,row02CofactorSlice (256+i))=275109611343200 := by
  decide +kernel
private theorem row02Cofactor9 : (∑ i∈Finset.range 32,row02CofactorSlice (288+i))=272326826920288 := by
  decide +kernel
private theorem row02Cofactor10 : (∑ i∈Finset.range 32,row02CofactorSlice (320+i))=269540203890016 := by
  decide +kernel
private theorem row02Cofactor11 : (∑ i∈Finset.range 32,row02CofactorSlice (352+i))=266749742252384 := by
  decide +kernel
private theorem row02Cofactor12 : (∑ i∈Finset.range 32,row02CofactorSlice (384+i))=263955442007392 := by
  decide +kernel
private theorem row02Cofactor13 : (∑ i∈Finset.range 32,row02CofactorSlice (416+i))=261157303155040 := by
  decide +kernel
private theorem row02Cofactor14 : (∑ i∈Finset.range 32,row02CofactorSlice (448+i))=258355325695328 := by
  decide +kernel
private theorem row02Cofactor15 : (∑ i∈Finset.range 32,row02CofactorSlice (480+i))=255549509628256 := by
  decide +kernel
private theorem row02Cofactor16 : (∑ i∈Finset.range 32,row02CofactorSlice (512+i))=252739854953824 := by
  decide +kernel
private theorem row02Cofactor17 : (∑ i∈Finset.range 32,row02CofactorSlice (544+i))=249926361672032 := by
  decide +kernel
private theorem row02Cofactor18 : (∑ i∈Finset.range 32,row02CofactorSlice (576+i))=247109029782880 := by
  decide +kernel
private theorem row02Cofactor19 : (∑ i∈Finset.range 32,row02CofactorSlice (608+i))=244287859286368 := by
  decide +kernel
private theorem row02Cofactor20 : (∑ i∈Finset.range 32,row02CofactorSlice (640+i))=241462850182496 := by
  decide +kernel
private theorem row02Cofactor21 : (∑ i∈Finset.range 32,row02CofactorSlice (672+i))=238634002471264 := by
  decide +kernel
private theorem row02Cofactor22 : (∑ i∈Finset.range 32,row02CofactorSlice (704+i))=235801316152672 := by
  decide +kernel
private theorem row02Cofactor23 : (∑ i∈Finset.range 32,row02CofactorSlice (736+i))=232965424820753 := by
  decide +kernel
private theorem row02Cofactor24 : (∑ i∈Finset.range 6,row02CofactorSlice (768+i))=39755999387869 := by
  decide +kernel

private theorem row02Cofactor_count : fastShearCount 1048575 6328613949 773 5118 234290=6406023160689294 := by
  have p0 : (∑ i∈Finset.range 32,row02CofactorSlice i)=297233696861536 := by simpa only [Nat.zero_add] using row02Cofactor0
  have p1 : (∑ i∈Finset.range 64,row02CofactorSlice i)=591715318159040 := join row02CofactorSlice 32 32 297233696861536 294481621297504 p0 row02Cofactor1
  have p2 : (∑ i∈Finset.range 96,row02CofactorSlice i)=883441025285152 := join row02CofactorSlice 64 32 591715318159040 291725707126112 p1 row02Cofactor2
  have p3 : (∑ i∈Finset.range 128,row02CofactorSlice i)=1172406979632512 := join row02CofactorSlice 96 32 883441025285152 288965954347360 p2 row02Cofactor3
  have p4 : (∑ i∈Finset.range 160,row02CofactorSlice i)=1458609342593760 := join row02CofactorSlice 128 32 1172406979632512 286202362961248 p3 row02Cofactor4
  have p5 : (∑ i∈Finset.range 192,row02CofactorSlice i)=1742044275561536 := join row02CofactorSlice 160 32 1458609342593760 283434932967776 p4 row02Cofactor5
  have p6 : (∑ i∈Finset.range 224,row02CofactorSlice i)=2022707939928480 := join row02CofactorSlice 192 32 1742044275561536 280663664366944 p5 row02Cofactor6
  have p7 : (∑ i∈Finset.range 256,row02CofactorSlice i)=2300596497087232 := join row02CofactorSlice 224 32 2022707939928480 277888557158752 p6 row02Cofactor7
  have p8 : (∑ i∈Finset.range 288,row02CofactorSlice i)=2575706108430432 := join row02CofactorSlice 256 32 2300596497087232 275109611343200 p7 row02Cofactor8
  have p9 : (∑ i∈Finset.range 320,row02CofactorSlice i)=2848032935350720 := join row02CofactorSlice 288 32 2575706108430432 272326826920288 p8 row02Cofactor9
  have p10 : (∑ i∈Finset.range 352,row02CofactorSlice i)=3117573139240736 := join row02CofactorSlice 320 32 2848032935350720 269540203890016 p9 row02Cofactor10
  have p11 : (∑ i∈Finset.range 384,row02CofactorSlice i)=3384322881493120 := join row02CofactorSlice 352 32 3117573139240736 266749742252384 p10 row02Cofactor11
  have p12 : (∑ i∈Finset.range 416,row02CofactorSlice i)=3648278323500512 := join row02CofactorSlice 384 32 3384322881493120 263955442007392 p11 row02Cofactor12
  have p13 : (∑ i∈Finset.range 448,row02CofactorSlice i)=3909435626655552 := join row02CofactorSlice 416 32 3648278323500512 261157303155040 p12 row02Cofactor13
  have p14 : (∑ i∈Finset.range 480,row02CofactorSlice i)=4167790952350880 := join row02CofactorSlice 448 32 3909435626655552 258355325695328 p13 row02Cofactor14
  have p15 : (∑ i∈Finset.range 512,row02CofactorSlice i)=4423340461979136 := join row02CofactorSlice 480 32 4167790952350880 255549509628256 p14 row02Cofactor15
  have p16 : (∑ i∈Finset.range 544,row02CofactorSlice i)=4676080316932960 := join row02CofactorSlice 512 32 4423340461979136 252739854953824 p15 row02Cofactor16
  have p17 : (∑ i∈Finset.range 576,row02CofactorSlice i)=4926006678604992 := join row02CofactorSlice 544 32 4676080316932960 249926361672032 p16 row02Cofactor17
  have p18 : (∑ i∈Finset.range 608,row02CofactorSlice i)=5173115708387872 := join row02CofactorSlice 576 32 4926006678604992 247109029782880 p17 row02Cofactor18
  have p19 : (∑ i∈Finset.range 640,row02CofactorSlice i)=5417403567674240 := join row02CofactorSlice 608 32 5173115708387872 244287859286368 p18 row02Cofactor19
  have p20 : (∑ i∈Finset.range 672,row02CofactorSlice i)=5658866417856736 := join row02CofactorSlice 640 32 5417403567674240 241462850182496 p19 row02Cofactor20
  have p21 : (∑ i∈Finset.range 704,row02CofactorSlice i)=5897500420328000 := join row02CofactorSlice 672 32 5658866417856736 238634002471264 p20 row02Cofactor21
  have p22 : (∑ i∈Finset.range 736,row02CofactorSlice i)=6133301736480672 := join row02CofactorSlice 704 32 5897500420328000 235801316152672 p21 row02Cofactor22
  have p23 : (∑ i∈Finset.range 768,row02CofactorSlice i)=6366267161301425 := join row02CofactorSlice 736 32 6133301736480672 232965424820753 p22 row02Cofactor23
  have p24 : (∑ i∈Finset.range 774,row02CofactorSlice i)=6406023160689294 := join row02CofactorSlice 768 6 6366267161301425 39755999387869 p23 row02Cofactor24
  exact p24

private def plan2 : ExteriorPlan := ⟨2000,774,256,7,235,5122⟩

private theorem row02_endpoint : plan2.numeric 1048575 5510000 1482269 2097152 199017 7872 234290 := by
  unfold ExteriorPlan.numeric
  dsimp only
  rw [show plan2.weight 1482269 2097152 199017 7872=6334123949 by decide,
    show 6334123949-5510000=6328613949 by decide,
    show plan2.s=774 by rfl, show plan2.J=5122 by rfl,
    show 774-1=773 by decide, show 5122-4=5118 by decide]
  rw [fastShearCount_eq _ _ _ _ _ (by decide),fastShearCount_eq _ _ _ _ _ (by decide),
    row02Source_count,row02Cofactor_count]
  simp only [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private def row03SourceSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityShear 1048575 6336186201 774 5122 237275 k r

private theorem row03Source0 : (∑ i∈Finset.range 32,row03SourceSlice (0+i))=297914731567424 := by
  decide +kernel
private theorem row03Source1 : (∑ i∈Finset.range 32,row03SourceSlice (32+i))=295160459617600 := by
  decide +kernel
private theorem row03Source2 : (∑ i∈Finset.range 32,row03SourceSlice (64+i))=292402300154176 := by
  decide +kernel
private theorem row03Source3 : (∑ i∈Finset.range 32,row03SourceSlice (96+i))=289640253177152 := by
  decide +kernel
private theorem row03Source4 : (∑ i∈Finset.range 32,row03SourceSlice (128+i))=286874318686528 := by
  decide +kernel
private theorem row03Source5 : (∑ i∈Finset.range 32,row03SourceSlice (160+i))=284104496682304 := by
  decide +kernel
private theorem row03Source6 : (∑ i∈Finset.range 32,row03SourceSlice (192+i))=281330787164480 := by
  decide +kernel
private theorem row03Source7 : (∑ i∈Finset.range 32,row03SourceSlice (224+i))=278553190133056 := by
  decide +kernel
private theorem row03Source8 : (∑ i∈Finset.range 32,row03SourceSlice (256+i))=275771705588032 := by
  decide +kernel
private theorem row03Source9 : (∑ i∈Finset.range 32,row03SourceSlice (288+i))=272986333529408 := by
  decide +kernel
private theorem row03Source10 : (∑ i∈Finset.range 32,row03SourceSlice (320+i))=270197073957184 := by
  decide +kernel
private theorem row03Source11 : (∑ i∈Finset.range 32,row03SourceSlice (352+i))=267403926871360 := by
  decide +kernel
private theorem row03Source12 : (∑ i∈Finset.range 32,row03SourceSlice (384+i))=264606892271936 := by
  decide +kernel
private theorem row03Source13 : (∑ i∈Finset.range 32,row03SourceSlice (416+i))=261805970158912 := by
  decide +kernel
private theorem row03Source14 : (∑ i∈Finset.range 32,row03SourceSlice (448+i))=259001160532288 := by
  decide +kernel
private theorem row03Source15 : (∑ i∈Finset.range 32,row03SourceSlice (480+i))=256192463392064 := by
  decide +kernel
private theorem row03Source16 : (∑ i∈Finset.range 32,row03SourceSlice (512+i))=253379878738240 := by
  decide +kernel
private theorem row03Source17 : (∑ i∈Finset.range 32,row03SourceSlice (544+i))=250563406570816 := by
  decide +kernel
private theorem row03Source18 : (∑ i∈Finset.range 32,row03SourceSlice (576+i))=247743046889792 := by
  decide +kernel
private theorem row03Source19 : (∑ i∈Finset.range 32,row03SourceSlice (608+i))=244918799695168 := by
  decide +kernel
private theorem row03Source20 : (∑ i∈Finset.range 32,row03SourceSlice (640+i))=242090664986944 := by
  decide +kernel
private theorem row03Source21 : (∑ i∈Finset.range 32,row03SourceSlice (672+i))=239258642765120 := by
  decide +kernel
private theorem row03Source22 : (∑ i∈Finset.range 32,row03SourceSlice (704+i))=236422733029696 := by
  decide +kernel
private theorem row03Source23 : (∑ i∈Finset.range 32,row03SourceSlice (736+i))=233583482403961 := by
  decide +kernel
private theorem row03Source24 : (∑ i∈Finset.range 7,row03SourceSlice (768+i))=47100411648838 := by
  decide +kernel

private theorem row03Source_count : fastShearCount 1048575 6336186201 774 5122 237275=6429007130212479 := by
  have p0 : (∑ i∈Finset.range 32,row03SourceSlice i)=297914731567424 := by simpa only [Nat.zero_add] using row03Source0
  have p1 : (∑ i∈Finset.range 64,row03SourceSlice i)=593075191185024 := join row03SourceSlice 32 32 297914731567424 295160459617600 p0 row03Source1
  have p2 : (∑ i∈Finset.range 96,row03SourceSlice i)=885477491339200 := join row03SourceSlice 64 32 593075191185024 292402300154176 p1 row03Source2
  have p3 : (∑ i∈Finset.range 128,row03SourceSlice i)=1175117744516352 := join row03SourceSlice 96 32 885477491339200 289640253177152 p2 row03Source3
  have p4 : (∑ i∈Finset.range 160,row03SourceSlice i)=1461992063202880 := join row03SourceSlice 128 32 1175117744516352 286874318686528 p3 row03Source4
  have p5 : (∑ i∈Finset.range 192,row03SourceSlice i)=1746096559885184 := join row03SourceSlice 160 32 1461992063202880 284104496682304 p4 row03Source5
  have p6 : (∑ i∈Finset.range 224,row03SourceSlice i)=2027427347049664 := join row03SourceSlice 192 32 1746096559885184 281330787164480 p5 row03Source6
  have p7 : (∑ i∈Finset.range 256,row03SourceSlice i)=2305980537182720 := join row03SourceSlice 224 32 2027427347049664 278553190133056 p6 row03Source7
  have p8 : (∑ i∈Finset.range 288,row03SourceSlice i)=2581752242770752 := join row03SourceSlice 256 32 2305980537182720 275771705588032 p7 row03Source8
  have p9 : (∑ i∈Finset.range 320,row03SourceSlice i)=2854738576300160 := join row03SourceSlice 288 32 2581752242770752 272986333529408 p8 row03Source9
  have p10 : (∑ i∈Finset.range 352,row03SourceSlice i)=3124935650257344 := join row03SourceSlice 320 32 2854738576300160 270197073957184 p9 row03Source10
  have p11 : (∑ i∈Finset.range 384,row03SourceSlice i)=3392339577128704 := join row03SourceSlice 352 32 3124935650257344 267403926871360 p10 row03Source11
  have p12 : (∑ i∈Finset.range 416,row03SourceSlice i)=3656946469400640 := join row03SourceSlice 384 32 3392339577128704 264606892271936 p11 row03Source12
  have p13 : (∑ i∈Finset.range 448,row03SourceSlice i)=3918752439559552 := join row03SourceSlice 416 32 3656946469400640 261805970158912 p12 row03Source13
  have p14 : (∑ i∈Finset.range 480,row03SourceSlice i)=4177753600091840 := join row03SourceSlice 448 32 3918752439559552 259001160532288 p13 row03Source14
  have p15 : (∑ i∈Finset.range 512,row03SourceSlice i)=4433946063483904 := join row03SourceSlice 480 32 4177753600091840 256192463392064 p14 row03Source15
  have p16 : (∑ i∈Finset.range 544,row03SourceSlice i)=4687325942222144 := join row03SourceSlice 512 32 4433946063483904 253379878738240 p15 row03Source16
  have p17 : (∑ i∈Finset.range 576,row03SourceSlice i)=4937889348792960 := join row03SourceSlice 544 32 4687325942222144 250563406570816 p16 row03Source17
  have p18 : (∑ i∈Finset.range 608,row03SourceSlice i)=5185632395682752 := join row03SourceSlice 576 32 4937889348792960 247743046889792 p17 row03Source18
  have p19 : (∑ i∈Finset.range 640,row03SourceSlice i)=5430551195377920 := join row03SourceSlice 608 32 5185632395682752 244918799695168 p18 row03Source19
  have p20 : (∑ i∈Finset.range 672,row03SourceSlice i)=5672641860364864 := join row03SourceSlice 640 32 5430551195377920 242090664986944 p19 row03Source20
  have p21 : (∑ i∈Finset.range 704,row03SourceSlice i)=5911900503129984 := join row03SourceSlice 672 32 5672641860364864 239258642765120 p20 row03Source21
  have p22 : (∑ i∈Finset.range 736,row03SourceSlice i)=6148323236159680 := join row03SourceSlice 704 32 5911900503129984 236422733029696 p21 row03Source22
  have p23 : (∑ i∈Finset.range 768,row03SourceSlice i)=6381906718563641 := join row03SourceSlice 736 32 6148323236159680 233583482403961 p22 row03Source23
  have p24 : (∑ i∈Finset.range 775,row03SourceSlice i)=6429007130212479 := join row03SourceSlice 768 7 6381906718563641 47100411648838 p23 row03Source24
  exact p24

private def row03CofactorSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityShear 1048575 6330676201 773 5118 237275 k r

private theorem row03Cofactor0 : (∑ i∈Finset.range 32,row03CofactorSlice (0+i))=297402595406272 := by
  decide +kernel
private theorem row03Cofactor1 : (∑ i∈Finset.range 32,row03CofactorSlice (32+i))=294650470936000 := by
  decide +kernel
private theorem row03Cofactor2 : (∑ i∈Finset.range 32,row03CofactorSlice (64+i))=291894458952128 := by
  decide +kernel
private theorem row03Cofactor3 : (∑ i∈Finset.range 32,row03CofactorSlice (96+i))=289134559454656 := by
  decide +kernel
private theorem row03Cofactor4 : (∑ i∈Finset.range 32,row03CofactorSlice (128+i))=286370772443584 := by
  decide +kernel
private theorem row03Cofactor5 : (∑ i∈Finset.range 32,row03CofactorSlice (160+i))=283603097918912 := by
  decide +kernel
private theorem row03Cofactor6 : (∑ i∈Finset.range 32,row03CofactorSlice (192+i))=280831535880640 := by
  decide +kernel
private theorem row03Cofactor7 : (∑ i∈Finset.range 32,row03CofactorSlice (224+i))=278056086328768 := by
  decide +kernel
private theorem row03Cofactor8 : (∑ i∈Finset.range 32,row03CofactorSlice (256+i))=275276749263296 := by
  decide +kernel
private theorem row03Cofactor9 : (∑ i∈Finset.range 32,row03CofactorSlice (288+i))=272493524684224 := by
  decide +kernel
private theorem row03Cofactor10 : (∑ i∈Finset.range 32,row03CofactorSlice (320+i))=269706412591552 := by
  decide +kernel
private theorem row03Cofactor11 : (∑ i∈Finset.range 32,row03CofactorSlice (352+i))=266915412985280 := by
  decide +kernel
private theorem row03Cofactor12 : (∑ i∈Finset.range 32,row03CofactorSlice (384+i))=264120525865408 := by
  decide +kernel
private theorem row03Cofactor13 : (∑ i∈Finset.range 32,row03CofactorSlice (416+i))=261321751231936 := by
  decide +kernel
private theorem row03Cofactor14 : (∑ i∈Finset.range 32,row03CofactorSlice (448+i))=258519089084864 := by
  decide +kernel
private theorem row03Cofactor15 : (∑ i∈Finset.range 32,row03CofactorSlice (480+i))=255712539424192 := by
  decide +kernel
private theorem row03Cofactor16 : (∑ i∈Finset.range 32,row03CofactorSlice (512+i))=252902102249920 := by
  decide +kernel
private theorem row03Cofactor17 : (∑ i∈Finset.range 32,row03CofactorSlice (544+i))=250087777562048 := by
  decide +kernel
private theorem row03Cofactor18 : (∑ i∈Finset.range 32,row03CofactorSlice (576+i))=247269565360576 := by
  decide +kernel
private theorem row03Cofactor19 : (∑ i∈Finset.range 32,row03CofactorSlice (608+i))=244447465645504 := by
  decide +kernel
private theorem row03Cofactor20 : (∑ i∈Finset.range 32,row03CofactorSlice (640+i))=241621478416832 := by
  decide +kernel
private theorem row03Cofactor21 : (∑ i∈Finset.range 32,row03CofactorSlice (672+i))=238791603674560 := by
  decide +kernel
private theorem row03Cofactor22 : (∑ i∈Finset.range 32,row03CofactorSlice (704+i))=235957841418688 := by
  decide +kernel
private theorem row03Cofactor23 : (∑ i∈Finset.range 32,row03CofactorSlice (736+i))=233120841780056 := by
  decide +kernel
private theorem row03Cofactor24 : (∑ i∈Finset.range 6,row03CofactorSlice (768+i))=39782604186157 := by
  decide +kernel

private theorem row03Cofactor_count : fastShearCount 1048575 6330676201 773 5118 237275=6409990862746053 := by
  have p0 : (∑ i∈Finset.range 32,row03CofactorSlice i)=297402595406272 := by simpa only [Nat.zero_add] using row03Cofactor0
  have p1 : (∑ i∈Finset.range 64,row03CofactorSlice i)=592053066342272 := join row03CofactorSlice 32 32 297402595406272 294650470936000 p0 row03Cofactor1
  have p2 : (∑ i∈Finset.range 96,row03CofactorSlice i)=883947525294400 := join row03CofactorSlice 64 32 592053066342272 291894458952128 p1 row03Cofactor2
  have p3 : (∑ i∈Finset.range 128,row03CofactorSlice i)=1173082084749056 := join row03CofactorSlice 96 32 883947525294400 289134559454656 p2 row03Cofactor3
  have p4 : (∑ i∈Finset.range 160,row03CofactorSlice i)=1459452857192640 := join row03CofactorSlice 128 32 1173082084749056 286370772443584 p3 row03Cofactor4
  have p5 : (∑ i∈Finset.range 192,row03CofactorSlice i)=1743055955111552 := join row03CofactorSlice 160 32 1459452857192640 283603097918912 p4 row03Cofactor5
  have p6 : (∑ i∈Finset.range 224,row03CofactorSlice i)=2023887490992192 := join row03CofactorSlice 192 32 1743055955111552 280831535880640 p5 row03Cofactor6
  have p7 : (∑ i∈Finset.range 256,row03CofactorSlice i)=2301943577320960 := join row03CofactorSlice 224 32 2023887490992192 278056086328768 p6 row03Cofactor7
  have p8 : (∑ i∈Finset.range 288,row03CofactorSlice i)=2577220326584256 := join row03CofactorSlice 256 32 2301943577320960 275276749263296 p7 row03Cofactor8
  have p9 : (∑ i∈Finset.range 320,row03CofactorSlice i)=2849713851268480 := join row03CofactorSlice 288 32 2577220326584256 272493524684224 p8 row03Cofactor9
  have p10 : (∑ i∈Finset.range 352,row03CofactorSlice i)=3119420263860032 := join row03CofactorSlice 320 32 2849713851268480 269706412591552 p9 row03Cofactor10
  have p11 : (∑ i∈Finset.range 384,row03CofactorSlice i)=3386335676845312 := join row03CofactorSlice 352 32 3119420263860032 266915412985280 p10 row03Cofactor11
  have p12 : (∑ i∈Finset.range 416,row03CofactorSlice i)=3650456202710720 := join row03CofactorSlice 384 32 3386335676845312 264120525865408 p11 row03Cofactor12
  have p13 : (∑ i∈Finset.range 448,row03CofactorSlice i)=3911777953942656 := join row03CofactorSlice 416 32 3650456202710720 261321751231936 p12 row03Cofactor13
  have p14 : (∑ i∈Finset.range 480,row03CofactorSlice i)=4170297043027520 := join row03CofactorSlice 448 32 3911777953942656 258519089084864 p13 row03Cofactor14
  have p15 : (∑ i∈Finset.range 512,row03CofactorSlice i)=4426009582451712 := join row03CofactorSlice 480 32 4170297043027520 255712539424192 p14 row03Cofactor15
  have p16 : (∑ i∈Finset.range 544,row03CofactorSlice i)=4678911684701632 := join row03CofactorSlice 512 32 4426009582451712 252902102249920 p15 row03Cofactor16
  have p17 : (∑ i∈Finset.range 576,row03CofactorSlice i)=4928999462263680 := join row03CofactorSlice 544 32 4678911684701632 250087777562048 p16 row03Cofactor17
  have p18 : (∑ i∈Finset.range 608,row03CofactorSlice i)=5176269027624256 := join row03CofactorSlice 576 32 4928999462263680 247269565360576 p17 row03Cofactor18
  have p19 : (∑ i∈Finset.range 640,row03CofactorSlice i)=5420716493269760 := join row03CofactorSlice 608 32 5176269027624256 244447465645504 p18 row03Cofactor19
  have p20 : (∑ i∈Finset.range 672,row03CofactorSlice i)=5662337971686592 := join row03CofactorSlice 640 32 5420716493269760 241621478416832 p19 row03Cofactor20
  have p21 : (∑ i∈Finset.range 704,row03CofactorSlice i)=5901129575361152 := join row03CofactorSlice 672 32 5662337971686592 238791603674560 p20 row03Cofactor21
  have p22 : (∑ i∈Finset.range 736,row03CofactorSlice i)=6137087416779840 := join row03CofactorSlice 704 32 5901129575361152 235957841418688 p21 row03Cofactor22
  have p23 : (∑ i∈Finset.range 768,row03CofactorSlice i)=6370208258559896 := join row03CofactorSlice 736 32 6137087416779840 233120841780056 p22 row03Cofactor23
  have p24 : (∑ i∈Finset.range 774,row03CofactorSlice i)=6409990862746053 := join row03CofactorSlice 768 6 6370208258559896 39782604186157 p23 row03Cofactor24
  exact p24

private def plan3 : ExteriorPlan := ⟨2000,774,256,7,235,5122⟩

private theorem row03_endpoint : plan3.numeric 1048575 5510000 1482269 2097152 203495 7965 237275 := by
  unfold ExteriorPlan.numeric
  dsimp only
  rw [show plan3.weight 1482269 2097152 203495 7965=6336186201 by decide,
    show 6336186201-5510000=6330676201 by decide,
    show plan3.s=774 by rfl, show plan3.J=5122 by rfl,
    show 774-1=773 by decide, show 5122-4=5118 by decide]
  rw [fastShearCount_eq _ _ _ _ _ (by decide),fastShearCount_eq _ _ _ _ _ (by decide),
    row03Source_count,row03Cofactor_count]
  simp only [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private def row04SourceSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityShear 1048575 6338248439 774 5122 240260 k r

private theorem row04Source0 : (∑ i∈Finset.range 32,row04SourceSlice (0+i))=298083760948720 := by
  decide +kernel
private theorem row04Source1 : (∑ i∈Finset.range 32,row04SourceSlice (32+i))=295329440092656 := by
  decide +kernel
private theorem row04Source2 : (∑ i∈Finset.range 32,row04SourceSlice (64+i))=292571182816752 := by
  decide +kernel
private theorem row04Source3 : (∑ i∈Finset.range 32,row04SourceSlice (96+i))=289808989121008 := by
  decide +kernel
private theorem row04Source4 : (∑ i∈Finset.range 32,row04SourceSlice (128+i))=287042859005424 := by
  decide +kernel
private theorem row04Source5 : (∑ i∈Finset.range 32,row04SourceSlice (160+i))=284272792470000 := by
  decide +kernel
private theorem row04Source6 : (∑ i∈Finset.range 32,row04SourceSlice (192+i))=281498789514736 := by
  decide +kernel
private theorem row04Source7 : (∑ i∈Finset.range 32,row04SourceSlice (224+i))=278720850139632 := by
  decide +kernel
private theorem row04Source8 : (∑ i∈Finset.range 32,row04SourceSlice (256+i))=275938974344688 := by
  decide +kernel
private theorem row04Source9 : (∑ i∈Finset.range 32,row04SourceSlice (288+i))=273153162129904 := by
  decide +kernel
private theorem row04Source10 : (∑ i∈Finset.range 32,row04SourceSlice (320+i))=270363413495280 := by
  decide +kernel
private theorem row04Source11 : (∑ i∈Finset.range 32,row04SourceSlice (352+i))=267569728440816 := by
  decide +kernel
private theorem row04Source12 : (∑ i∈Finset.range 32,row04SourceSlice (384+i))=264772106966512 := by
  decide +kernel
private theorem row04Source13 : (∑ i∈Finset.range 32,row04SourceSlice (416+i))=261970549072368 := by
  decide +kernel
private theorem row04Source14 : (∑ i∈Finset.range 32,row04SourceSlice (448+i))=259165054758384 := by
  decide +kernel
private theorem row04Source15 : (∑ i∈Finset.range 32,row04SourceSlice (480+i))=256355624024560 := by
  decide +kernel
private theorem row04Source16 : (∑ i∈Finset.range 32,row04SourceSlice (512+i))=253542256870896 := by
  decide +kernel
private theorem row04Source17 : (∑ i∈Finset.range 32,row04SourceSlice (544+i))=250724953297392 := by
  decide +kernel
private theorem row04Source18 : (∑ i∈Finset.range 32,row04SourceSlice (576+i))=247903713304048 := by
  decide +kernel
private theorem row04Source19 : (∑ i∈Finset.range 32,row04SourceSlice (608+i))=245078536890864 := by
  decide +kernel
private theorem row04Source20 : (∑ i∈Finset.range 32,row04SourceSlice (640+i))=242249424057840 := by
  decide +kernel
private theorem row04Source21 : (∑ i∈Finset.range 32,row04SourceSlice (672+i))=239416374804976 := by
  decide +kernel
private theorem row04Source22 : (∑ i∈Finset.range 32,row04SourceSlice (704+i))=236579389132272 := by
  decide +kernel
private theorem row04Source23 : (∑ i∈Finset.range 32,row04SourceSlice (736+i))=233739028612422 := by
  decide +kernel
private theorem row04Source24 : (∑ i∈Finset.range 7,row04SourceSlice (768+i))=47131876316098 := by
  decide +kernel

private theorem row04Source_count : fastShearCount 1048575 6338248439 774 5122 240260=6432982830628248 := by
  have p0 : (∑ i∈Finset.range 32,row04SourceSlice i)=298083760948720 := by simpa only [Nat.zero_add] using row04Source0
  have p1 : (∑ i∈Finset.range 64,row04SourceSlice i)=593413201041376 := join row04SourceSlice 32 32 298083760948720 295329440092656 p0 row04Source1
  have p2 : (∑ i∈Finset.range 96,row04SourceSlice i)=885984383858128 := join row04SourceSlice 64 32 593413201041376 292571182816752 p1 row04Source2
  have p3 : (∑ i∈Finset.range 128,row04SourceSlice i)=1175793372979136 := join row04SourceSlice 96 32 885984383858128 289808989121008 p2 row04Source3
  have p4 : (∑ i∈Finset.range 160,row04SourceSlice i)=1462836231984560 := join row04SourceSlice 128 32 1175793372979136 287042859005424 p3 row04Source4
  have p5 : (∑ i∈Finset.range 192,row04SourceSlice i)=1747109024454560 := join row04SourceSlice 160 32 1462836231984560 284272792470000 p4 row04Source5
  have p6 : (∑ i∈Finset.range 224,row04SourceSlice i)=2028607813969296 := join row04SourceSlice 192 32 1747109024454560 281498789514736 p5 row04Source6
  have p7 : (∑ i∈Finset.range 256,row04SourceSlice i)=2307328664108928 := join row04SourceSlice 224 32 2028607813969296 278720850139632 p6 row04Source7
  have p8 : (∑ i∈Finset.range 288,row04SourceSlice i)=2583267638453616 := join row04SourceSlice 256 32 2307328664108928 275938974344688 p7 row04Source8
  have p9 : (∑ i∈Finset.range 320,row04SourceSlice i)=2856420800583520 := join row04SourceSlice 288 32 2583267638453616 273153162129904 p8 row04Source9
  have p10 : (∑ i∈Finset.range 352,row04SourceSlice i)=3126784214078800 := join row04SourceSlice 320 32 2856420800583520 270363413495280 p9 row04Source10
  have p11 : (∑ i∈Finset.range 384,row04SourceSlice i)=3394353942519616 := join row04SourceSlice 352 32 3126784214078800 267569728440816 p10 row04Source11
  have p12 : (∑ i∈Finset.range 416,row04SourceSlice i)=3659126049486128 := join row04SourceSlice 384 32 3394353942519616 264772106966512 p11 row04Source12
  have p13 : (∑ i∈Finset.range 448,row04SourceSlice i)=3921096598558496 := join row04SourceSlice 416 32 3659126049486128 261970549072368 p12 row04Source13
  have p14 : (∑ i∈Finset.range 480,row04SourceSlice i)=4180261653316880 := join row04SourceSlice 448 32 3921096598558496 259165054758384 p13 row04Source14
  have p15 : (∑ i∈Finset.range 512,row04SourceSlice i)=4436617277341440 := join row04SourceSlice 480 32 4180261653316880 256355624024560 p14 row04Source15
  have p16 : (∑ i∈Finset.range 544,row04SourceSlice i)=4690159534212336 := join row04SourceSlice 512 32 4436617277341440 253542256870896 p15 row04Source16
  have p17 : (∑ i∈Finset.range 576,row04SourceSlice i)=4940884487509728 := join row04SourceSlice 544 32 4690159534212336 250724953297392 p16 row04Source17
  have p18 : (∑ i∈Finset.range 608,row04SourceSlice i)=5188788200813776 := join row04SourceSlice 576 32 4940884487509728 247903713304048 p17 row04Source18
  have p19 : (∑ i∈Finset.range 640,row04SourceSlice i)=5433866737704640 := join row04SourceSlice 608 32 5188788200813776 245078536890864 p18 row04Source19
  have p20 : (∑ i∈Finset.range 672,row04SourceSlice i)=5676116161762480 := join row04SourceSlice 640 32 5433866737704640 242249424057840 p19 row04Source20
  have p21 : (∑ i∈Finset.range 704,row04SourceSlice i)=5915532536567456 := join row04SourceSlice 672 32 5676116161762480 239416374804976 p20 row04Source21
  have p22 : (∑ i∈Finset.range 736,row04SourceSlice i)=6152111925699728 := join row04SourceSlice 704 32 5915532536567456 236579389132272 p21 row04Source22
  have p23 : (∑ i∈Finset.range 768,row04SourceSlice i)=6385850954312150 := join row04SourceSlice 736 32 6152111925699728 233739028612422 p22 row04Source23
  have p24 : (∑ i∈Finset.range 775,row04SourceSlice i)=6432982830628248 := join row04SourceSlice 768 7 6385850954312150 47131876316098 p23 row04Source24
  exact p24

private def row04CofactorSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityShear 1048575 6332738439 773 5118 240260 k r

private theorem row04Cofactor0 : (∑ i∈Finset.range 32,row04CofactorSlice (0+i))=297571492804336 := by
  decide +kernel
private theorem row04Cofactor1 : (∑ i∈Finset.range 32,row04CofactorSlice (32+i))=294819319427824 := by
  decide +kernel
private theorem row04Cofactor2 : (∑ i∈Finset.range 32,row04CofactorSlice (64+i))=292063209631472 := by
  decide +kernel
private theorem row04Cofactor3 : (∑ i∈Finset.range 32,row04CofactorSlice (96+i))=289303163415280 := by
  decide +kernel
private theorem row04Cofactor4 : (∑ i∈Finset.range 32,row04CofactorSlice (128+i))=286539180779248 := by
  decide +kernel
private theorem row04Cofactor5 : (∑ i∈Finset.range 32,row04CofactorSlice (160+i))=283771261723376 := by
  decide +kernel
private theorem row04Cofactor6 : (∑ i∈Finset.range 32,row04CofactorSlice (192+i))=280999406247664 := by
  decide +kernel
private theorem row04Cofactor7 : (∑ i∈Finset.range 32,row04CofactorSlice (224+i))=278223614352112 := by
  decide +kernel
private theorem row04Cofactor8 : (∑ i∈Finset.range 32,row04CofactorSlice (256+i))=275443886036720 := by
  decide +kernel
private theorem row04Cofactor9 : (∑ i∈Finset.range 32,row04CofactorSlice (288+i))=272660221301488 := by
  decide +kernel
private theorem row04Cofactor10 : (∑ i∈Finset.range 32,row04CofactorSlice (320+i))=269872620146416 := by
  decide +kernel
private theorem row04Cofactor11 : (∑ i∈Finset.range 32,row04CofactorSlice (352+i))=267081082571504 := by
  decide +kernel
private theorem row04Cofactor12 : (∑ i∈Finset.range 32,row04CofactorSlice (384+i))=264285608576752 := by
  decide +kernel
private theorem row04Cofactor13 : (∑ i∈Finset.range 32,row04CofactorSlice (416+i))=261486198162160 := by
  decide +kernel
private theorem row04Cofactor14 : (∑ i∈Finset.range 32,row04CofactorSlice (448+i))=258682851327728 := by
  decide +kernel
private theorem row04Cofactor15 : (∑ i∈Finset.range 32,row04CofactorSlice (480+i))=255875568073456 := by
  decide +kernel
private theorem row04Cofactor16 : (∑ i∈Finset.range 32,row04CofactorSlice (512+i))=253064348399344 := by
  decide +kernel
private theorem row04Cofactor17 : (∑ i∈Finset.range 32,row04CofactorSlice (544+i))=250249192305392 := by
  decide +kernel
private theorem row04Cofactor18 : (∑ i∈Finset.range 32,row04CofactorSlice (576+i))=247430099791600 := by
  decide +kernel
private theorem row04Cofactor19 : (∑ i∈Finset.range 32,row04CofactorSlice (608+i))=244607070857968 := by
  decide +kernel
private theorem row04Cofactor20 : (∑ i∈Finset.range 32,row04CofactorSlice (640+i))=241780105504496 := by
  decide +kernel
private theorem row04Cofactor21 : (∑ i∈Finset.range 32,row04CofactorSlice (672+i))=238949203731184 := by
  decide +kernel
private theorem row04Cofactor22 : (∑ i∈Finset.range 32,row04CofactorSlice (704+i))=236114365538032 := by
  decide +kernel
private theorem row04Cofactor23 : (∑ i∈Finset.range 32,row04CofactorSlice (736+i))=233276257593893 := by
  decide +kernel
private theorem row04Cofactor24 : (∑ i∈Finset.range 6,row04CofactorSlice (768+i))=39809208788179 := by
  decide +kernel

private theorem row04Cofactor_count : fastShearCount 1048575 6332738439 773 5118 240260=6413958537087624 := by
  have p0 : (∑ i∈Finset.range 32,row04CofactorSlice i)=297571492804336 := by simpa only [Nat.zero_add] using row04Cofactor0
  have p1 : (∑ i∈Finset.range 64,row04CofactorSlice i)=592390812232160 := join row04CofactorSlice 32 32 297571492804336 294819319427824 p0 row04Cofactor1
  have p2 : (∑ i∈Finset.range 96,row04CofactorSlice i)=884454021863632 := join row04CofactorSlice 64 32 592390812232160 292063209631472 p1 row04Cofactor2
  have p3 : (∑ i∈Finset.range 128,row04CofactorSlice i)=1173757185278912 := join row04CofactorSlice 96 32 884454021863632 289303163415280 p2 row04Cofactor3
  have p4 : (∑ i∈Finset.range 160,row04CofactorSlice i)=1460296366058160 := join row04CofactorSlice 128 32 1173757185278912 286539180779248 p3 row04Cofactor4
  have p5 : (∑ i∈Finset.range 192,row04CofactorSlice i)=1744067627781536 := join row04CofactorSlice 160 32 1460296366058160 283771261723376 p4 row04Cofactor5
  have p6 : (∑ i∈Finset.range 224,row04CofactorSlice i)=2025067034029200 := join row04CofactorSlice 192 32 1744067627781536 280999406247664 p5 row04Cofactor6
  have p7 : (∑ i∈Finset.range 256,row04CofactorSlice i)=2303290648381312 := join row04CofactorSlice 224 32 2025067034029200 278223614352112 p6 row04Cofactor7
  have p8 : (∑ i∈Finset.range 288,row04CofactorSlice i)=2578734534418032 := join row04CofactorSlice 256 32 2303290648381312 275443886036720 p7 row04Cofactor8
  have p9 : (∑ i∈Finset.range 320,row04CofactorSlice i)=2851394755719520 := join row04CofactorSlice 288 32 2578734534418032 272660221301488 p8 row04Cofactor9
  have p10 : (∑ i∈Finset.range 352,row04CofactorSlice i)=3121267375865936 := join row04CofactorSlice 320 32 2851394755719520 269872620146416 p9 row04Cofactor10
  have p11 : (∑ i∈Finset.range 384,row04CofactorSlice i)=3388348458437440 := join row04CofactorSlice 352 32 3121267375865936 267081082571504 p10 row04Cofactor11
  have p12 : (∑ i∈Finset.range 416,row04CofactorSlice i)=3652634067014192 := join row04CofactorSlice 384 32 3388348458437440 264285608576752 p11 row04Cofactor12
  have p13 : (∑ i∈Finset.range 448,row04CofactorSlice i)=3914120265176352 := join row04CofactorSlice 416 32 3652634067014192 261486198162160 p12 row04Cofactor13
  have p14 : (∑ i∈Finset.range 480,row04CofactorSlice i)=4172803116504080 := join row04CofactorSlice 448 32 3914120265176352 258682851327728 p13 row04Cofactor14
  have p15 : (∑ i∈Finset.range 512,row04CofactorSlice i)=4428678684577536 := join row04CofactorSlice 480 32 4172803116504080 255875568073456 p14 row04Cofactor15
  have p16 : (∑ i∈Finset.range 544,row04CofactorSlice i)=4681743032976880 := join row04CofactorSlice 512 32 4428678684577536 253064348399344 p15 row04Cofactor16
  have p17 : (∑ i∈Finset.range 576,row04CofactorSlice i)=4931992225282272 := join row04CofactorSlice 544 32 4681743032976880 250249192305392 p16 row04Cofactor17
  have p18 : (∑ i∈Finset.range 608,row04CofactorSlice i)=5179422325073872 := join row04CofactorSlice 576 32 4931992225282272 247430099791600 p17 row04Cofactor18
  have p19 : (∑ i∈Finset.range 640,row04CofactorSlice i)=5424029395931840 := join row04CofactorSlice 608 32 5179422325073872 244607070857968 p18 row04Cofactor19
  have p20 : (∑ i∈Finset.range 672,row04CofactorSlice i)=5665809501436336 := join row04CofactorSlice 640 32 5424029395931840 241780105504496 p19 row04Cofactor20
  have p21 : (∑ i∈Finset.range 704,row04CofactorSlice i)=5904758705167520 := join row04CofactorSlice 672 32 5665809501436336 238949203731184 p20 row04Cofactor21
  have p22 : (∑ i∈Finset.range 736,row04CofactorSlice i)=6140873070705552 := join row04CofactorSlice 704 32 5904758705167520 236114365538032 p21 row04Cofactor22
  have p23 : (∑ i∈Finset.range 768,row04CofactorSlice i)=6374149328299445 := join row04CofactorSlice 736 32 6140873070705552 233276257593893 p22 row04Cofactor23
  have p24 : (∑ i∈Finset.range 774,row04CofactorSlice i)=6413958537087624 := join row04CofactorSlice 768 6 6374149328299445 39809208788179 p23 row04Cofactor24
  exact p24

private def plan4 : ExteriorPlan := ⟨2000,774,256,7,235,5122⟩

private theorem row04_endpoint : plan4.numeric 1048575 5510000 1482269 2097152 207972 8057 240260 := by
  unfold ExteriorPlan.numeric
  dsimp only
  rw [show plan4.weight 1482269 2097152 207972 8057=6338248439 by decide,
    show 6338248439-5510000=6332738439 by decide,
    show plan4.s=774 by rfl, show plan4.J=5122 by rfl,
    show 774-1=773 by decide, show 5122-4=5118 by decide]
  rw [fastShearCount_eq _ _ _ _ _ (by decide),fastShearCount_eq _ _ _ _ _ (by decide),
    row04Source_count,row04Cofactor_count]
  simp only [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private def row05SourceSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityShear 1048575 6340311603 774 5122 243245 k r

private theorem row05Source0 : (∑ i∈Finset.range 32,row05SourceSlice (0+i))=298252866232400 := by
  decide +kernel
private theorem row05Source1 : (∑ i∈Finset.range 32,row05SourceSlice (32+i))=295498496470096 := by
  decide +kernel
private theorem row05Source2 : (∑ i∈Finset.range 32,row05SourceSlice (64+i))=292740141381712 := by
  decide +kernel
private theorem row05Source3 : (∑ i∈Finset.range 32,row05SourceSlice (96+i))=289977800967248 := by
  decide +kernel
private theorem row05Source4 : (∑ i∈Finset.range 32,row05SourceSlice (128+i))=287211475226704 := by
  decide +kernel
private theorem row05Source5 : (∑ i∈Finset.range 32,row05SourceSlice (160+i))=284441164160080 := by
  decide +kernel
private theorem row05Source6 : (∑ i∈Finset.range 32,row05SourceSlice (192+i))=281666867767376 := by
  decide +kernel
private theorem row05Source7 : (∑ i∈Finset.range 32,row05SourceSlice (224+i))=278888586048592 := by
  decide +kernel
private theorem row05Source8 : (∑ i∈Finset.range 32,row05SourceSlice (256+i))=276106319003728 := by
  decide +kernel
private theorem row05Source9 : (∑ i∈Finset.range 32,row05SourceSlice (288+i))=273320066632784 := by
  decide +kernel
private theorem row05Source10 : (∑ i∈Finset.range 32,row05SourceSlice (320+i))=270529828935760 := by
  decide +kernel
private theorem row05Source11 : (∑ i∈Finset.range 32,row05SourceSlice (352+i))=267735605912656 := by
  decide +kernel
private theorem row05Source12 : (∑ i∈Finset.range 32,row05SourceSlice (384+i))=264937397563472 := by
  decide +kernel
private theorem row05Source13 : (∑ i∈Finset.range 32,row05SourceSlice (416+i))=262135203888208 := by
  decide +kernel
private theorem row05Source14 : (∑ i∈Finset.range 32,row05SourceSlice (448+i))=259329024886864 := by
  decide +kernel
private theorem row05Source15 : (∑ i∈Finset.range 32,row05SourceSlice (480+i))=256518860559440 := by
  decide +kernel
private theorem row05Source16 : (∑ i∈Finset.range 32,row05SourceSlice (512+i))=253704710905936 := by
  decide +kernel
private theorem row05Source17 : (∑ i∈Finset.range 32,row05SourceSlice (544+i))=250886575926352 := by
  decide +kernel
private theorem row05Source18 : (∑ i∈Finset.range 32,row05SourceSlice (576+i))=248064455620688 := by
  decide +kernel
private theorem row05Source19 : (∑ i∈Finset.range 32,row05SourceSlice (608+i))=245238349988944 := by
  decide +kernel
private theorem row05Source20 : (∑ i∈Finset.range 32,row05SourceSlice (640+i))=242408259031120 := by
  decide +kernel
private theorem row05Source21 : (∑ i∈Finset.range 32,row05SourceSlice (672+i))=239574182747216 := by
  decide +kernel
private theorem row05Source22 : (∑ i∈Finset.range 32,row05SourceSlice (704+i))=236736121137232 := by
  decide +kernel
private theorem row05Source23 : (∑ i∈Finset.range 32,row05SourceSlice (736+i))=233894650652419 := by
  decide +kernel
private theorem row05Source24 : (∑ i∈Finset.range 7,row05SourceSlice (768+i))=47163356338753 := by
  decide +kernel

private theorem row05Source_count : fastShearCount 1048575 6340311603 774 5122 243245=6436960367985780 := by
  have p0 : (∑ i∈Finset.range 32,row05SourceSlice i)=298252866232400 := by simpa only [Nat.zero_add] using row05Source0
  have p1 : (∑ i∈Finset.range 64,row05SourceSlice i)=593751362702496 := join row05SourceSlice 32 32 298252866232400 295498496470096 p0 row05Source1
  have p2 : (∑ i∈Finset.range 96,row05SourceSlice i)=886491504084208 := join row05SourceSlice 64 32 593751362702496 292740141381712 p1 row05Source2
  have p3 : (∑ i∈Finset.range 128,row05SourceSlice i)=1176469305051456 := join row05SourceSlice 96 32 886491504084208 289977800967248 p2 row05Source3
  have p4 : (∑ i∈Finset.range 160,row05SourceSlice i)=1463680780278160 := join row05SourceSlice 128 32 1176469305051456 287211475226704 p3 row05Source4
  have p5 : (∑ i∈Finset.range 192,row05SourceSlice i)=1748121944438240 := join row05SourceSlice 160 32 1463680780278160 284441164160080 p4 row05Source5
  have p6 : (∑ i∈Finset.range 224,row05SourceSlice i)=2029788812205616 := join row05SourceSlice 192 32 1748121944438240 281666867767376 p5 row05Source6
  have p7 : (∑ i∈Finset.range 256,row05SourceSlice i)=2308677398254208 := join row05SourceSlice 224 32 2029788812205616 278888586048592 p6 row05Source7
  have p8 : (∑ i∈Finset.range 288,row05SourceSlice i)=2584783717257936 := join row05SourceSlice 256 32 2308677398254208 276106319003728 p7 row05Source8
  have p9 : (∑ i∈Finset.range 320,row05SourceSlice i)=2858103783890720 := join row05SourceSlice 288 32 2584783717257936 273320066632784 p8 row05Source9
  have p10 : (∑ i∈Finset.range 352,row05SourceSlice i)=3128633612826480 := join row05SourceSlice 320 32 2858103783890720 270529828935760 p9 row05Source10
  have p11 : (∑ i∈Finset.range 384,row05SourceSlice i)=3396369218739136 := join row05SourceSlice 352 32 3128633612826480 267735605912656 p10 row05Source11
  have p12 : (∑ i∈Finset.range 416,row05SourceSlice i)=3661306616302608 := join row05SourceSlice 384 32 3396369218739136 264937397563472 p11 row05Source12
  have p13 : (∑ i∈Finset.range 448,row05SourceSlice i)=3923441820190816 := join row05SourceSlice 416 32 3661306616302608 262135203888208 p12 row05Source13
  have p14 : (∑ i∈Finset.range 480,row05SourceSlice i)=4182770845077680 := join row05SourceSlice 448 32 3923441820190816 259329024886864 p13 row05Source14
  have p15 : (∑ i∈Finset.range 512,row05SourceSlice i)=4439289705637120 := join row05SourceSlice 480 32 4182770845077680 256518860559440 p14 row05Source15
  have p16 : (∑ i∈Finset.range 544,row05SourceSlice i)=4692994416543056 := join row05SourceSlice 512 32 4439289705637120 253704710905936 p15 row05Source16
  have p17 : (∑ i∈Finset.range 576,row05SourceSlice i)=4943880992469408 := join row05SourceSlice 544 32 4692994416543056 250886575926352 p16 row05Source17
  have p18 : (∑ i∈Finset.range 608,row05SourceSlice i)=5191945448090096 := join row05SourceSlice 576 32 4943880992469408 248064455620688 p17 row05Source18
  have p19 : (∑ i∈Finset.range 640,row05SourceSlice i)=5437183798079040 := join row05SourceSlice 608 32 5191945448090096 245238349988944 p18 row05Source19
  have p20 : (∑ i∈Finset.range 672,row05SourceSlice i)=5679592057110160 := join row05SourceSlice 640 32 5437183798079040 242408259031120 p19 row05Source20
  have p21 : (∑ i∈Finset.range 704,row05SourceSlice i)=5919166239857376 := join row05SourceSlice 672 32 5679592057110160 239574182747216 p20 row05Source21
  have p22 : (∑ i∈Finset.range 736,row05SourceSlice i)=6155902360994608 := join row05SourceSlice 704 32 5919166239857376 236736121137232 p21 row05Source22
  have p23 : (∑ i∈Finset.range 768,row05SourceSlice i)=6389797011647027 := join row05SourceSlice 736 32 6155902360994608 233894650652419 p22 row05Source23
  have p24 : (∑ i∈Finset.range 775,row05SourceSlice i)=6436960367985780 := join row05SourceSlice 768 7 6389797011647027 47163356338753 p23 row05Source24
  exact p24

private def row05CofactorSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityShear 1048575 6334801603 773 5118 243245 k r

private theorem row05Cofactor0 : (∑ i∈Finset.range 32,row05CofactorSlice (0+i))=297740466045520 := by
  decide +kernel
private theorem row05Cofactor1 : (∑ i∈Finset.range 32,row05CofactorSlice (32+i))=294988243762768 := by
  decide +kernel
private theorem row05Cofactor2 : (∑ i∈Finset.range 32,row05CofactorSlice (64+i))=292232036153936 := by
  decide +kernel
private theorem row05Cofactor3 : (∑ i∈Finset.range 32,row05CofactorSlice (96+i))=289471843219024 := by
  decide +kernel
private theorem row05Cofactor4 : (∑ i∈Finset.range 32,row05CofactorSlice (128+i))=286707664958032 := by
  decide +kernel
private theorem row05Cofactor5 : (∑ i∈Finset.range 32,row05CofactorSlice (160+i))=283939501370960 := by
  decide +kernel
private theorem row05Cofactor6 : (∑ i∈Finset.range 32,row05CofactorSlice (192+i))=281167352457808 := by
  decide +kernel
private theorem row05Cofactor7 : (∑ i∈Finset.range 32,row05CofactorSlice (224+i))=278391218218576 := by
  decide +kernel
private theorem row05Cofactor8 : (∑ i∈Finset.range 32,row05CofactorSlice (256+i))=275611098653264 := by
  decide +kernel
private theorem row05Cofactor9 : (∑ i∈Finset.range 32,row05CofactorSlice (288+i))=272826993761872 := by
  decide +kernel
private theorem row05Cofactor10 : (∑ i∈Finset.range 32,row05CofactorSlice (320+i))=270038903544400 := by
  decide +kernel
private theorem row05Cofactor11 : (∑ i∈Finset.range 32,row05CofactorSlice (352+i))=267246828000848 := by
  decide +kernel
private theorem row05Cofactor12 : (∑ i∈Finset.range 32,row05CofactorSlice (384+i))=264450767131216 := by
  decide +kernel
private theorem row05Cofactor13 : (∑ i∈Finset.range 32,row05CofactorSlice (416+i))=261650720935504 := by
  decide +kernel
private theorem row05Cofactor14 : (∑ i∈Finset.range 32,row05CofactorSlice (448+i))=258846689413712 := by
  decide +kernel
private theorem row05Cofactor15 : (∑ i∈Finset.range 32,row05CofactorSlice (480+i))=256038672565840 := by
  decide +kernel
private theorem row05Cofactor16 : (∑ i∈Finset.range 32,row05CofactorSlice (512+i))=253226670391888 := by
  decide +kernel
private theorem row05Cofactor17 : (∑ i∈Finset.range 32,row05CofactorSlice (544+i))=250410682891856 := by
  decide +kernel
private theorem row05Cofactor18 : (∑ i∈Finset.range 32,row05CofactorSlice (576+i))=247590710065744 := by
  decide +kernel
private theorem row05Cofactor19 : (∑ i∈Finset.range 32,row05CofactorSlice (608+i))=244766751913552 := by
  decide +kernel
private theorem row05Cofactor20 : (∑ i∈Finset.range 32,row05CofactorSlice (640+i))=241938808435280 := by
  decide +kernel
private theorem row05Cofactor21 : (∑ i∈Finset.range 32,row05CofactorSlice (672+i))=239106879630928 := by
  decide +kernel
private theorem row05Cofactor22 : (∑ i∈Finset.range 32,row05CofactorSlice (704+i))=236270965500496 := by
  decide +kernel
private theorem row05Cofactor23 : (∑ i∈Finset.range 32,row05CofactorSlice (736+i))=233431749171668 := by
  decide +kernel
private theorem row05Cofactor24 : (∑ i∈Finset.range 6,row05CofactorSlice (768+i))=39835826371795 := by
  decide +kernel

private theorem row05Cofactor_count : fastShearCount 1048575 6334801603 773 5118 243245=6417928044566487 := by
  have p0 : (∑ i∈Finset.range 32,row05CofactorSlice i)=297740466045520 := by simpa only [Nat.zero_add] using row05Cofactor0
  have p1 : (∑ i∈Finset.range 64,row05CofactorSlice i)=592728709808288 := join row05CofactorSlice 32 32 297740466045520 294988243762768 p0 row05Cofactor1
  have p2 : (∑ i∈Finset.range 96,row05CofactorSlice i)=884960745962224 := join row05CofactorSlice 64 32 592728709808288 292232036153936 p1 row05Cofactor2
  have p3 : (∑ i∈Finset.range 128,row05CofactorSlice i)=1174432589181248 := join row05CofactorSlice 96 32 884960745962224 289471843219024 p2 row05Cofactor3
  have p4 : (∑ i∈Finset.range 160,row05CofactorSlice i)=1461140254139280 := join row05CofactorSlice 128 32 1174432589181248 286707664958032 p3 row05Cofactor4
  have p5 : (∑ i∈Finset.range 192,row05CofactorSlice i)=1745079755510240 := join row05CofactorSlice 160 32 1461140254139280 283939501370960 p4 row05Cofactor5
  have p6 : (∑ i∈Finset.range 224,row05CofactorSlice i)=2026247107968048 := join row05CofactorSlice 192 32 1745079755510240 281167352457808 p5 row05Cofactor6
  have p7 : (∑ i∈Finset.range 256,row05CofactorSlice i)=2304638326186624 := join row05CofactorSlice 224 32 2026247107968048 278391218218576 p6 row05Cofactor7
  have p8 : (∑ i∈Finset.range 288,row05CofactorSlice i)=2580249424839888 := join row05CofactorSlice 256 32 2304638326186624 275611098653264 p7 row05Cofactor8
  have p9 : (∑ i∈Finset.range 320,row05CofactorSlice i)=2853076418601760 := join row05CofactorSlice 288 32 2580249424839888 272826993761872 p8 row05Cofactor9
  have p10 : (∑ i∈Finset.range 352,row05CofactorSlice i)=3123115322146160 := join row05CofactorSlice 320 32 2853076418601760 270038903544400 p9 row05Cofactor10
  have p11 : (∑ i∈Finset.range 384,row05CofactorSlice i)=3390362150147008 := join row05CofactorSlice 352 32 3123115322146160 267246828000848 p10 row05Cofactor11
  have p12 : (∑ i∈Finset.range 416,row05CofactorSlice i)=3654812917278224 := join row05CofactorSlice 384 32 3390362150147008 264450767131216 p11 row05Cofactor12
  have p13 : (∑ i∈Finset.range 448,row05CofactorSlice i)=3916463638213728 := join row05CofactorSlice 416 32 3654812917278224 261650720935504 p12 row05Cofactor13
  have p14 : (∑ i∈Finset.range 480,row05CofactorSlice i)=4175310327627440 := join row05CofactorSlice 448 32 3916463638213728 258846689413712 p13 row05Cofactor14
  have p15 : (∑ i∈Finset.range 512,row05CofactorSlice i)=4431349000193280 := join row05CofactorSlice 480 32 4175310327627440 256038672565840 p14 row05Cofactor15
  have p16 : (∑ i∈Finset.range 544,row05CofactorSlice i)=4684575670585168 := join row05CofactorSlice 512 32 4431349000193280 253226670391888 p15 row05Cofactor16
  have p17 : (∑ i∈Finset.range 576,row05CofactorSlice i)=4934986353477024 := join row05CofactorSlice 544 32 4684575670585168 250410682891856 p16 row05Cofactor17
  have p18 : (∑ i∈Finset.range 608,row05CofactorSlice i)=5182577063542768 := join row05CofactorSlice 576 32 4934986353477024 247590710065744 p17 row05Cofactor18
  have p19 : (∑ i∈Finset.range 640,row05CofactorSlice i)=5427343815456320 := join row05CofactorSlice 608 32 5182577063542768 244766751913552 p18 row05Cofactor19
  have p20 : (∑ i∈Finset.range 672,row05CofactorSlice i)=5669282623891600 := join row05CofactorSlice 640 32 5427343815456320 241938808435280 p19 row05Cofactor20
  have p21 : (∑ i∈Finset.range 704,row05CofactorSlice i)=5908389503522528 := join row05CofactorSlice 672 32 5669282623891600 239106879630928 p20 row05Cofactor21
  have p22 : (∑ i∈Finset.range 736,row05CofactorSlice i)=6144660469023024 := join row05CofactorSlice 704 32 5908389503522528 236270965500496 p21 row05Cofactor22
  have p23 : (∑ i∈Finset.range 768,row05CofactorSlice i)=6378092218194692 := join row05CofactorSlice 736 32 6144660469023024 233431749171668 p22 row05Cofactor23
  have p24 : (∑ i∈Finset.range 774,row05CofactorSlice i)=6417928044566487 := join row05CofactorSlice 768 6 6378092218194692 39835826371795 p23 row05Cofactor24
  exact p24

private def plan5 : ExteriorPlan := ⟨2000,774,256,7,235,5122⟩

private theorem row05_endpoint : plan5.numeric 1048575 5510000 1482269 2097152 212450 8148 243245 := by
  unfold ExteriorPlan.numeric
  dsimp only
  rw [show plan5.weight 1482269 2097152 212450 8148=6340311603 by decide,
    show 6340311603-5510000=6334801603 by decide,
    show plan5.s=774 by rfl, show plan5.J=5122 by rfl,
    show 774-1=773 by decide, show 5122-4=5118 by decide]
  rw [fastShearCount_eq _ _ _ _ _ (by decide),fastShearCount_eq _ _ _ _ _ (by decide),
    row05Source_count,row05Cofactor_count]
  simp only [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private def row06SourceSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityShear 1048575 6342374753 774 5122 246231 k r

private theorem row06Source0 : (∑ i∈Finset.range 32,row06SourceSlice (0+i))=298421970365792 := by
  decide +kernel
private theorem row06Source1 : (∑ i∈Finset.range 32,row06SourceSlice (32+i))=295667551680864 := by
  decide +kernel
private theorem row06Source2 : (∑ i∈Finset.range 32,row06SourceSlice (64+i))=292909098747232 := by
  decide +kernel
private theorem row06Source3 : (∑ i∈Finset.range 32,row06SourceSlice (96+i))=290146611564896 := by
  decide +kernel
private theorem row06Source4 : (∑ i∈Finset.range 32,row06SourceSlice (128+i))=287380090133856 := by
  decide +kernel
private theorem row06Source5 : (∑ i∈Finset.range 32,row06SourceSlice (160+i))=284609534454112 := by
  decide +kernel
private theorem row06Source6 : (∑ i∈Finset.range 32,row06SourceSlice (192+i))=281834944525664 := by
  decide +kernel
private theorem row06Source7 : (∑ i∈Finset.range 32,row06SourceSlice (224+i))=279056320348512 := by
  decide +kernel
private theorem row06Source8 : (∑ i∈Finset.range 32,row06SourceSlice (256+i))=276273661922656 := by
  decide +kernel
private theorem row06Source9 : (∑ i∈Finset.range 32,row06SourceSlice (288+i))=273486969248096 := by
  decide +kernel
private theorem row06Source10 : (∑ i∈Finset.range 32,row06SourceSlice (320+i))=270696242324832 := by
  decide +kernel
private theorem row06Source11 : (∑ i∈Finset.range 32,row06SourceSlice (352+i))=267901481152864 := by
  decide +kernel
private theorem row06Source12 : (∑ i∈Finset.range 32,row06SourceSlice (384+i))=265102685732192 := by
  decide +kernel
private theorem row06Source13 : (∑ i∈Finset.range 32,row06SourceSlice (416+i))=262299856062816 := by
  decide +kernel
private theorem row06Source14 : (∑ i∈Finset.range 32,row06SourceSlice (448+i))=259492992144736 := by
  decide +kernel
private theorem row06Source15 : (∑ i∈Finset.range 32,row06SourceSlice (480+i))=256682093977952 := by
  decide +kernel
private theorem row06Source16 : (∑ i∈Finset.range 32,row06SourceSlice (512+i))=253867161562464 := by
  decide +kernel
private theorem row06Source17 : (∑ i∈Finset.range 32,row06SourceSlice (544+i))=251048194898272 := by
  decide +kernel
private theorem row06Source18 : (∑ i∈Finset.range 32,row06SourceSlice (576+i))=248225193985376 := by
  decide +kernel
private theorem row06Source19 : (∑ i∈Finset.range 32,row06SourceSlice (608+i))=245398158823776 := by
  decide +kernel
private theorem row06Source20 : (∑ i∈Finset.range 32,row06SourceSlice (640+i))=242567089413472 := by
  decide +kernel
private theorem row06Source21 : (∑ i∈Finset.range 32,row06SourceSlice (672+i))=239731985754464 := by
  decide +kernel
private theorem row06Source22 : (∑ i∈Finset.range 32,row06SourceSlice (704+i))=236892847846752 := by
  decide +kernel
private theorem row06Source23 : (∑ i∈Finset.range 32,row06SourceSlice (736+i))=234050267079079 := by
  decide +kernel
private theorem row06Source24 : (∑ i∈Finset.range 7,row06SourceSlice (768+i))=47194835213878 := by
  decide +kernel

private theorem row06Source_count : fastShearCount 1048575 6342374753 774 5122 246231=6440937838964605 := by
  have p0 : (∑ i∈Finset.range 32,row06SourceSlice i)=298421970365792 := by simpa only [Nat.zero_add] using row06Source0
  have p1 : (∑ i∈Finset.range 64,row06SourceSlice i)=594089522046656 := join row06SourceSlice 32 32 298421970365792 295667551680864 p0 row06Source1
  have p2 : (∑ i∈Finset.range 96,row06SourceSlice i)=886998620793888 := join row06SourceSlice 64 32 594089522046656 292909098747232 p1 row06Source2
  have p3 : (∑ i∈Finset.range 128,row06SourceSlice i)=1177145232358784 := join row06SourceSlice 96 32 886998620793888 290146611564896 p2 row06Source3
  have p4 : (∑ i∈Finset.range 160,row06SourceSlice i)=1464525322492640 := join row06SourceSlice 128 32 1177145232358784 287380090133856 p3 row06Source4
  have p5 : (∑ i∈Finset.range 192,row06SourceSlice i)=1749134856946752 := join row06SourceSlice 160 32 1464525322492640 284609534454112 p4 row06Source5
  have p6 : (∑ i∈Finset.range 224,row06SourceSlice i)=2030969801472416 := join row06SourceSlice 192 32 1749134856946752 281834944525664 p5 row06Source6
  have p7 : (∑ i∈Finset.range 256,row06SourceSlice i)=2310026121820928 := join row06SourceSlice 224 32 2030969801472416 279056320348512 p6 row06Source7
  have p8 : (∑ i∈Finset.range 288,row06SourceSlice i)=2586299783743584 := join row06SourceSlice 256 32 2310026121820928 276273661922656 p7 row06Source8
  have p9 : (∑ i∈Finset.range 320,row06SourceSlice i)=2859786752991680 := join row06SourceSlice 288 32 2586299783743584 273486969248096 p8 row06Source9
  have p10 : (∑ i∈Finset.range 352,row06SourceSlice i)=3130482995316512 := join row06SourceSlice 320 32 2859786752991680 270696242324832 p9 row06Source10
  have p11 : (∑ i∈Finset.range 384,row06SourceSlice i)=3398384476469376 := join row06SourceSlice 352 32 3130482995316512 267901481152864 p10 row06Source11
  have p12 : (∑ i∈Finset.range 416,row06SourceSlice i)=3663487162201568 := join row06SourceSlice 384 32 3398384476469376 265102685732192 p11 row06Source12
  have p13 : (∑ i∈Finset.range 448,row06SourceSlice i)=3925787018264384 := join row06SourceSlice 416 32 3663487162201568 262299856062816 p12 row06Source13
  have p14 : (∑ i∈Finset.range 480,row06SourceSlice i)=4185280010409120 := join row06SourceSlice 448 32 3925787018264384 259492992144736 p13 row06Source14
  have p15 : (∑ i∈Finset.range 512,row06SourceSlice i)=4441962104387072 := join row06SourceSlice 480 32 4185280010409120 256682093977952 p14 row06Source15
  have p16 : (∑ i∈Finset.range 544,row06SourceSlice i)=4695829265949536 := join row06SourceSlice 512 32 4441962104387072 253867161562464 p15 row06Source16
  have p17 : (∑ i∈Finset.range 576,row06SourceSlice i)=4946877460847808 := join row06SourceSlice 544 32 4695829265949536 251048194898272 p16 row06Source17
  have p18 : (∑ i∈Finset.range 608,row06SourceSlice i)=5195102654833184 := join row06SourceSlice 576 32 4946877460847808 248225193985376 p17 row06Source18
  have p19 : (∑ i∈Finset.range 640,row06SourceSlice i)=5440500813656960 := join row06SourceSlice 608 32 5195102654833184 245398158823776 p18 row06Source19
  have p20 : (∑ i∈Finset.range 672,row06SourceSlice i)=5683067903070432 := join row06SourceSlice 640 32 5440500813656960 242567089413472 p19 row06Source20
  have p21 : (∑ i∈Finset.range 704,row06SourceSlice i)=5922799888824896 := join row06SourceSlice 672 32 5683067903070432 239731985754464 p20 row06Source21
  have p22 : (∑ i∈Finset.range 736,row06SourceSlice i)=6159692736671648 := join row06SourceSlice 704 32 5922799888824896 236892847846752 p21 row06Source22
  have p23 : (∑ i∈Finset.range 768,row06SourceSlice i)=6393743003750727 := join row06SourceSlice 736 32 6159692736671648 234050267079079 p22 row06Source23
  have p24 : (∑ i∈Finset.range 775,row06SourceSlice i)=6440937838964605 := join row06SourceSlice 768 7 6393743003750727 47194835213878 p23 row06Source24
  exact p24

private def row06CofactorSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityShear 1048575 6336864753 773 5118 246231 k r

private theorem row06Cofactor0 : (∑ i∈Finset.range 32,row06CofactorSlice (0+i))=297909438137312 := by
  decide +kernel
private theorem row06Cofactor1 : (∑ i∈Finset.range 32,row06CofactorSlice (32+i))=295157166931936 := by
  decide +kernel
private theorem row06Cofactor2 : (∑ i∈Finset.range 32,row06CofactorSlice (64+i))=292400861477856 := by
  decide +kernel
private theorem row06Cofactor3 : (∑ i∈Finset.range 32,row06CofactorSlice (96+i))=289640521775072 := by
  decide +kernel
private theorem row06Cofactor4 : (∑ i∈Finset.range 32,row06CofactorSlice (128+i))=286876147823584 := by
  decide +kernel
private theorem row06Cofactor5 : (∑ i∈Finset.range 32,row06CofactorSlice (160+i))=284107739623392 := by
  decide +kernel
private theorem row06Cofactor6 : (∑ i∈Finset.range 32,row06CofactorSlice (192+i))=281335297174496 := by
  decide +kernel
private theorem row06Cofactor7 : (∑ i∈Finset.range 32,row06CofactorSlice (224+i))=278558820476896 := by
  decide +kernel
private theorem row06Cofactor8 : (∑ i∈Finset.range 32,row06CofactorSlice (256+i))=275778309530592 := by
  decide +kernel
private theorem row06Cofactor9 : (∑ i∈Finset.range 32,row06CofactorSlice (288+i))=272993764335584 := by
  decide +kernel
private theorem row06Cofactor10 : (∑ i∈Finset.range 32,row06CofactorSlice (320+i))=270205184891872 := by
  decide +kernel
private theorem row06Cofactor11 : (∑ i∈Finset.range 32,row06CofactorSlice (352+i))=267412571199456 := by
  decide +kernel
private theorem row06Cofactor12 : (∑ i∈Finset.range 32,row06CofactorSlice (384+i))=264615923258336 := by
  decide +kernel
private theorem row06Cofactor13 : (∑ i∈Finset.range 32,row06CofactorSlice (416+i))=261815241068512 := by
  decide +kernel
private theorem row06Cofactor14 : (∑ i∈Finset.range 32,row06CofactorSlice (448+i))=259010524629984 := by
  decide +kernel
private theorem row06Cofactor15 : (∑ i∈Finset.range 32,row06CofactorSlice (480+i))=256201773942752 := by
  decide +kernel
private theorem row06Cofactor16 : (∑ i∈Finset.range 32,row06CofactorSlice (512+i))=253388989006816 := by
  decide +kernel
private theorem row06Cofactor17 : (∑ i∈Finset.range 32,row06CofactorSlice (544+i))=250572169822176 := by
  decide +kernel
private theorem row06Cofactor18 : (∑ i∈Finset.range 32,row06CofactorSlice (576+i))=247751316388832 := by
  decide +kernel
private theorem row06Cofactor19 : (∑ i∈Finset.range 32,row06CofactorSlice (608+i))=244926428706784 := by
  decide +kernel
private theorem row06Cofactor20 : (∑ i∈Finset.range 32,row06CofactorSlice (640+i))=242097506776032 := by
  decide +kernel
private theorem row06Cofactor21 : (∑ i∈Finset.range 32,row06CofactorSlice (672+i))=239264550596576 := by
  decide +kernel
private theorem row06Cofactor22 : (∑ i∈Finset.range 32,row06CofactorSlice (704+i))=236427560168416 := by
  decide +kernel
private theorem row06Cofactor23 : (∑ i∈Finset.range 32,row06CofactorSlice (736+i))=233587235143878 := by
  decide +kernel
private theorem row06Cofactor24 : (∑ i∈Finset.range 6,row06CofactorSlice (768+i))=39862442986645 := by
  decide +kernel

private theorem row06Cofactor_count : fastShearCount 1048575 6336864753 773 5118 246231=6421897485873787 := by
  have p0 : (∑ i∈Finset.range 32,row06CofactorSlice i)=297909438137312 := by simpa only [Nat.zero_add] using row06Cofactor0
  have p1 : (∑ i∈Finset.range 64,row06CofactorSlice i)=593066605069248 := join row06CofactorSlice 32 32 297909438137312 295157166931936 p0 row06Cofactor1
  have p2 : (∑ i∈Finset.range 96,row06CofactorSlice i)=885467466547104 := join row06CofactorSlice 64 32 593066605069248 292400861477856 p1 row06Cofactor2
  have p3 : (∑ i∈Finset.range 128,row06CofactorSlice i)=1175107988322176 := join row06CofactorSlice 96 32 885467466547104 289640521775072 p2 row06Cofactor3
  have p4 : (∑ i∈Finset.range 160,row06CofactorSlice i)=1461984136145760 := join row06CofactorSlice 128 32 1175107988322176 286876147823584 p3 row06Cofactor4
  have p5 : (∑ i∈Finset.range 192,row06CofactorSlice i)=1746091875769152 := join row06CofactorSlice 160 32 1461984136145760 284107739623392 p4 row06Cofactor5
  have p6 : (∑ i∈Finset.range 224,row06CofactorSlice i)=2027427172943648 := join row06CofactorSlice 192 32 1746091875769152 281335297174496 p5 row06Cofactor6
  have p7 : (∑ i∈Finset.range 256,row06CofactorSlice i)=2305985993420544 := join row06CofactorSlice 224 32 2027427172943648 278558820476896 p6 row06Cofactor7
  have p8 : (∑ i∈Finset.range 288,row06CofactorSlice i)=2581764302951136 := join row06CofactorSlice 256 32 2305985993420544 275778309530592 p7 row06Cofactor8
  have p9 : (∑ i∈Finset.range 320,row06CofactorSlice i)=2854758067286720 := join row06CofactorSlice 288 32 2581764302951136 272993764335584 p8 row06Cofactor9
  have p10 : (∑ i∈Finset.range 352,row06CofactorSlice i)=3124963252178592 := join row06CofactorSlice 320 32 2854758067286720 270205184891872 p9 row06Cofactor10
  have p11 : (∑ i∈Finset.range 384,row06CofactorSlice i)=3392375823378048 := join row06CofactorSlice 352 32 3124963252178592 267412571199456 p10 row06Cofactor11
  have p12 : (∑ i∈Finset.range 416,row06CofactorSlice i)=3656991746636384 := join row06CofactorSlice 384 32 3392375823378048 264615923258336 p11 row06Cofactor12
  have p13 : (∑ i∈Finset.range 448,row06CofactorSlice i)=3918806987704896 := join row06CofactorSlice 416 32 3656991746636384 261815241068512 p12 row06Cofactor13
  have p14 : (∑ i∈Finset.range 480,row06CofactorSlice i)=4177817512334880 := join row06CofactorSlice 448 32 3918806987704896 259010524629984 p13 row06Cofactor14
  have p15 : (∑ i∈Finset.range 512,row06CofactorSlice i)=4434019286277632 := join row06CofactorSlice 480 32 4177817512334880 256201773942752 p14 row06Cofactor15
  have p16 : (∑ i∈Finset.range 544,row06CofactorSlice i)=4687408275284448 := join row06CofactorSlice 512 32 4434019286277632 253388989006816 p15 row06Cofactor16
  have p17 : (∑ i∈Finset.range 576,row06CofactorSlice i)=4937980445106624 := join row06CofactorSlice 544 32 4687408275284448 250572169822176 p16 row06Cofactor17
  have p18 : (∑ i∈Finset.range 608,row06CofactorSlice i)=5185731761495456 := join row06CofactorSlice 576 32 4937980445106624 247751316388832 p17 row06Cofactor18
  have p19 : (∑ i∈Finset.range 640,row06CofactorSlice i)=5430658190202240 := join row06CofactorSlice 608 32 5185731761495456 244926428706784 p18 row06Cofactor19
  have p20 : (∑ i∈Finset.range 672,row06CofactorSlice i)=5672755696978272 := join row06CofactorSlice 640 32 5430658190202240 242097506776032 p19 row06Cofactor20
  have p21 : (∑ i∈Finset.range 704,row06CofactorSlice i)=5912020247574848 := join row06CofactorSlice 672 32 5672755696978272 239264550596576 p20 row06Cofactor21
  have p22 : (∑ i∈Finset.range 736,row06CofactorSlice i)=6148447807743264 := join row06CofactorSlice 704 32 5912020247574848 236427560168416 p21 row06Cofactor22
  have p23 : (∑ i∈Finset.range 768,row06CofactorSlice i)=6382035042887142 := join row06CofactorSlice 736 32 6148447807743264 233587235143878 p22 row06Cofactor23
  have p24 : (∑ i∈Finset.range 774,row06CofactorSlice i)=6421897485873787 := join row06CofactorSlice 768 6 6382035042887142 39862442986645 p23 row06Cofactor24
  exact p24

private def plan6 : ExteriorPlan := ⟨2000,774,256,7,235,5122⟩

private theorem row06_endpoint : plan6.numeric 1048575 5510000 1482269 2097152 216927 8238 246231 := by
  unfold ExteriorPlan.numeric
  dsimp only
  rw [show plan6.weight 1482269 2097152 216927 8238=6342374753 by decide,
    show 6342374753-5510000=6336864753 by decide,
    show plan6.s=774 by rfl, show plan6.J=5122 by rfl,
    show 774-1=773 by decide, show 5122-4=5118 by decide]
  rw [fastShearCount_eq _ _ _ _ _ (by decide),fastShearCount_eq _ _ _ _ _ (by decide),
    row06Source_count,row06Cofactor_count]
  simp only [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private def row07SourceSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityShear 1048575 6344438843 774 5122 249216 k r

private theorem row07Source0 : (∑ i∈Finset.range 32,row07SourceSlice (0+i))=298591151551824 := by
  decide +kernel
private theorem row07Source1 : (∑ i∈Finset.range 32,row07SourceSlice (32+i))=295836683960656 := by
  decide +kernel
private theorem row07Source2 : (∑ i∈Finset.range 32,row07SourceSlice (64+i))=293078133214544 := by
  decide +kernel
private theorem row07Source3 : (∑ i∈Finset.range 32,row07SourceSlice (96+i))=290315499313488 := by
  decide +kernel
private theorem row07Source4 : (∑ i∈Finset.range 32,row07SourceSlice (128+i))=287548782257488 := by
  decide +kernel
private theorem row07Source5 : (∑ i∈Finset.range 32,row07SourceSlice (160+i))=284777982046544 := by
  decide +kernel
private theorem row07Source6 : (∑ i∈Finset.range 32,row07SourceSlice (192+i))=282003098680656 := by
  decide +kernel
private theorem row07Source7 : (∑ i∈Finset.range 32,row07SourceSlice (224+i))=279224132159824 := by
  decide +kernel
private theorem row07Source8 : (∑ i∈Finset.range 32,row07SourceSlice (256+i))=276441082484048 := by
  decide +kernel
private theorem row07Source9 : (∑ i∈Finset.range 32,row07SourceSlice (288+i))=273653949653328 := by
  decide +kernel
private theorem row07Source10 : (∑ i∈Finset.range 32,row07SourceSlice (320+i))=270862733667664 := by
  decide +kernel
private theorem row07Source11 : (∑ i∈Finset.range 32,row07SourceSlice (352+i))=268067434527056 := by
  decide +kernel
private theorem row07Source12 : (∑ i∈Finset.range 32,row07SourceSlice (384+i))=265268052231504 := by
  decide +kernel
private theorem row07Source13 : (∑ i∈Finset.range 32,row07SourceSlice (416+i))=262464586781008 := by
  decide +kernel
private theorem row07Source14 : (∑ i∈Finset.range 32,row07SourceSlice (448+i))=259657038175568 := by
  decide +kernel
private theorem row07Source15 : (∑ i∈Finset.range 32,row07SourceSlice (480+i))=256845406415184 := by
  decide +kernel
private theorem row07Source16 : (∑ i∈Finset.range 32,row07SourceSlice (512+i))=254029691499856 := by
  decide +kernel
private theorem row07Source17 : (∑ i∈Finset.range 32,row07SourceSlice (544+i))=251209893429584 := by
  decide +kernel
private theorem row07Source18 : (∑ i∈Finset.range 32,row07SourceSlice (576+i))=248386012204368 := by
  decide +kernel
private theorem row07Source19 : (∑ i∈Finset.range 32,row07SourceSlice (608+i))=245558047824208 := by
  decide +kernel
private theorem row07Source20 : (∑ i∈Finset.range 32,row07SourceSlice (640+i))=242726000289104 := by
  decide +kernel
private theorem row07Source21 : (∑ i∈Finset.range 32,row07SourceSlice (672+i))=239889869599056 := by
  decide +kernel
private theorem row07Source22 : (∑ i∈Finset.range 32,row07SourceSlice (704+i))=237049655754064 := by
  decide +kernel
private theorem row07Source23 : (∑ i∈Finset.range 32,row07SourceSlice (736+i))=234205964950598 := by
  decide +kernel
private theorem row07Source24 : (∑ i∈Finset.range 7,row07SourceSlice (768+i))=47226330591928 := by
  decide +kernel

private theorem row07Source_count : fastShearCount 1048575 6344438843 774 5122 249216=6444917213263150 := by
  have p0 : (∑ i∈Finset.range 32,row07SourceSlice i)=298591151551824 := by simpa only [Nat.zero_add] using row07Source0
  have p1 : (∑ i∈Finset.range 64,row07SourceSlice i)=594427835512480 := join row07SourceSlice 32 32 298591151551824 295836683960656 p0 row07Source1
  have p2 : (∑ i∈Finset.range 96,row07SourceSlice i)=887505968727024 := join row07SourceSlice 64 32 594427835512480 293078133214544 p1 row07Source2
  have p3 : (∑ i∈Finset.range 128,row07SourceSlice i)=1177821468040512 := join row07SourceSlice 96 32 887505968727024 290315499313488 p2 row07Source3
  have p4 : (∑ i∈Finset.range 160,row07SourceSlice i)=1465370250298000 := join row07SourceSlice 128 32 1177821468040512 287548782257488 p3 row07Source4
  have p5 : (∑ i∈Finset.range 192,row07SourceSlice i)=1750148232344544 := join row07SourceSlice 160 32 1465370250298000 284777982046544 p4 row07Source5
  have p6 : (∑ i∈Finset.range 224,row07SourceSlice i)=2032151331025200 := join row07SourceSlice 192 32 1750148232344544 282003098680656 p5 row07Source6
  have p7 : (∑ i∈Finset.range 256,row07SourceSlice i)=2311375463185024 := join row07SourceSlice 224 32 2032151331025200 279224132159824 p6 row07Source7
  have p8 : (∑ i∈Finset.range 288,row07SourceSlice i)=2587816545669072 := join row07SourceSlice 256 32 2311375463185024 276441082484048 p7 row07Source8
  have p9 : (∑ i∈Finset.range 320,row07SourceSlice i)=2861470495322400 := join row07SourceSlice 288 32 2587816545669072 273653949653328 p8 row07Source9
  have p10 : (∑ i∈Finset.range 352,row07SourceSlice i)=3132333228990064 := join row07SourceSlice 320 32 2861470495322400 270862733667664 p9 row07Source10
  have p11 : (∑ i∈Finset.range 384,row07SourceSlice i)=3400400663517120 := join row07SourceSlice 352 32 3132333228990064 268067434527056 p10 row07Source11
  have p12 : (∑ i∈Finset.range 416,row07SourceSlice i)=3665668715748624 := join row07SourceSlice 384 32 3400400663517120 265268052231504 p11 row07Source12
  have p13 : (∑ i∈Finset.range 448,row07SourceSlice i)=3928133302529632 := join row07SourceSlice 416 32 3665668715748624 262464586781008 p12 row07Source13
  have p14 : (∑ i∈Finset.range 480,row07SourceSlice i)=4187790340705200 := join row07SourceSlice 448 32 3928133302529632 259657038175568 p13 row07Source14
  have p15 : (∑ i∈Finset.range 512,row07SourceSlice i)=4444635747120384 := join row07SourceSlice 480 32 4187790340705200 256845406415184 p14 row07Source15
  have p16 : (∑ i∈Finset.range 544,row07SourceSlice i)=4698665438620240 := join row07SourceSlice 512 32 4444635747120384 254029691499856 p15 row07Source16
  have p17 : (∑ i∈Finset.range 576,row07SourceSlice i)=4949875332049824 := join row07SourceSlice 544 32 4698665438620240 251209893429584 p16 row07Source17
  have p18 : (∑ i∈Finset.range 608,row07SourceSlice i)=5198261344254192 := join row07SourceSlice 576 32 4949875332049824 248386012204368 p17 row07Source18
  have p19 : (∑ i∈Finset.range 640,row07SourceSlice i)=5443819392078400 := join row07SourceSlice 608 32 5198261344254192 245558047824208 p18 row07Source19
  have p20 : (∑ i∈Finset.range 672,row07SourceSlice i)=5686545392367504 := join row07SourceSlice 640 32 5443819392078400 242726000289104 p19 row07Source20
  have p21 : (∑ i∈Finset.range 704,row07SourceSlice i)=5926435261966560 := join row07SourceSlice 672 32 5686545392367504 239889869599056 p20 row07Source21
  have p22 : (∑ i∈Finset.range 736,row07SourceSlice i)=6163484917720624 := join row07SourceSlice 704 32 5926435261966560 237049655754064 p21 row07Source22
  have p23 : (∑ i∈Finset.range 768,row07SourceSlice i)=6397690882671222 := join row07SourceSlice 736 32 6163484917720624 234205964950598 p22 row07Source23
  have p24 : (∑ i∈Finset.range 775,row07SourceSlice i)=6444917213263150 := join row07SourceSlice 768 7 6397690882671222 47226330591928 p23 row07Source24
  exact p24

private def row07CofactorSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityShear 1048575 6338928843 773 5118 249216 k r

private theorem row07Cofactor0 : (∑ i∈Finset.range 32,row07CofactorSlice (0+i))=298078487221584 := by
  decide +kernel
private theorem row07Cofactor1 : (∑ i∈Finset.range 32,row07CofactorSlice (32+i))=295326167109968 := by
  decide +kernel
private theorem row07Cofactor2 : (∑ i∈Finset.range 32,row07CofactorSlice (64+i))=292569763843408 := by
  decide +kernel
private theorem row07Cofactor3 : (∑ i∈Finset.range 32,row07CofactorSlice (96+i))=289809277421904 := by
  decide +kernel
private theorem row07Cofactor4 : (∑ i∈Finset.range 32,row07CofactorSlice (128+i))=287044707845456 := by
  decide +kernel
private theorem row07Cofactor5 : (∑ i∈Finset.range 32,row07CofactorSlice (160+i))=284276055114064 := by
  decide +kernel
private theorem row07Cofactor6 : (∑ i∈Finset.range 32,row07CofactorSlice (192+i))=281503319227728 := by
  decide +kernel
private theorem row07Cofactor7 : (∑ i∈Finset.range 32,row07CofactorSlice (224+i))=278726500186448 := by
  decide +kernel
private theorem row07Cofactor8 : (∑ i∈Finset.range 32,row07CofactorSlice (256+i))=275945597990224 := by
  decide +kernel
private theorem row07Cofactor9 : (∑ i∈Finset.range 32,row07CofactorSlice (288+i))=273160612639056 := by
  decide +kernel
private theorem row07Cofactor10 : (∑ i∈Finset.range 32,row07CofactorSlice (320+i))=270371544132944 := by
  decide +kernel
private theorem row07Cofactor11 : (∑ i∈Finset.range 32,row07CofactorSlice (352+i))=267578392471888 := by
  decide +kernel
private theorem row07Cofactor12 : (∑ i∈Finset.range 32,row07CofactorSlice (384+i))=264781157655888 := by
  decide +kernel
private theorem row07Cofactor13 : (∑ i∈Finset.range 32,row07CofactorSlice (416+i))=261979839684944 := by
  decide +kernel
private theorem row07Cofactor14 : (∑ i∈Finset.range 32,row07CofactorSlice (448+i))=259174438559056 := by
  decide +kernel
private theorem row07Cofactor15 : (∑ i∈Finset.range 32,row07CofactorSlice (480+i))=256364954278224 := by
  decide +kernel
private theorem row07Cofactor16 : (∑ i∈Finset.range 32,row07CofactorSlice (512+i))=253551386842448 := by
  decide +kernel
private theorem row07Cofactor17 : (∑ i∈Finset.range 32,row07CofactorSlice (544+i))=250733736251728 := by
  decide +kernel
private theorem row07Cofactor18 : (∑ i∈Finset.range 32,row07CofactorSlice (576+i))=247912002506064 := by
  decide +kernel
private theorem row07Cofactor19 : (∑ i∈Finset.range 32,row07CofactorSlice (608+i))=245086185605456 := by
  decide +kernel
private theorem row07Cofactor20 : (∑ i∈Finset.range 32,row07CofactorSlice (640+i))=242256285549904 := by
  decide +kernel
private theorem row07Cofactor21 : (∑ i∈Finset.range 32,row07CofactorSlice (672+i))=239422302339408 := by
  decide +kernel
private theorem row07Cofactor22 : (∑ i∈Finset.range 32,row07CofactorSlice (704+i))=236584235973968 := by
  decide +kernel
private theorem row07Cofactor23 : (∑ i∈Finset.range 32,row07CofactorSlice (736+i))=233742802485577 := by
  decide +kernel
private theorem row07Cofactor24 : (∑ i∈Finset.range 6,row07CofactorSlice (768+i))=39889073551855 := by
  decide +kernel

private theorem row07Cofactor_count : fastShearCount 1048575 6338928843 773 5118 249216=6425868826489192 := by
  have p0 : (∑ i∈Finset.range 32,row07CofactorSlice i)=298078487221584 := by simpa only [Nat.zero_add] using row07Cofactor0
  have p1 : (∑ i∈Finset.range 64,row07CofactorSlice i)=593404654331552 := join row07CofactorSlice 32 32 298078487221584 295326167109968 p0 row07Cofactor1
  have p2 : (∑ i∈Finset.range 96,row07CofactorSlice i)=885974418174960 := join row07CofactorSlice 64 32 593404654331552 292569763843408 p1 row07Cofactor2
  have p3 : (∑ i∈Finset.range 128,row07CofactorSlice i)=1175783695596864 := join row07CofactorSlice 96 32 885974418174960 289809277421904 p2 row07Cofactor3
  have p4 : (∑ i∈Finset.range 160,row07CofactorSlice i)=1462828403442320 := join row07CofactorSlice 128 32 1175783695596864 287044707845456 p3 row07Cofactor4
  have p5 : (∑ i∈Finset.range 192,row07CofactorSlice i)=1747104458556384 := join row07CofactorSlice 160 32 1462828403442320 284276055114064 p4 row07Cofactor5
  have p6 : (∑ i∈Finset.range 224,row07CofactorSlice i)=2028607777784112 := join row07CofactorSlice 192 32 1747104458556384 281503319227728 p5 row07Cofactor6
  have p7 : (∑ i∈Finset.range 256,row07CofactorSlice i)=2307334277970560 := join row07CofactorSlice 224 32 2028607777784112 278726500186448 p6 row07Cofactor7
  have p8 : (∑ i∈Finset.range 288,row07CofactorSlice i)=2583279875960784 := join row07CofactorSlice 256 32 2307334277970560 275945597990224 p7 row07Cofactor8
  have p9 : (∑ i∈Finset.range 320,row07CofactorSlice i)=2856440488599840 := join row07CofactorSlice 288 32 2583279875960784 273160612639056 p8 row07Cofactor9
  have p10 : (∑ i∈Finset.range 352,row07CofactorSlice i)=3126812032732784 := join row07CofactorSlice 320 32 2856440488599840 270371544132944 p9 row07Cofactor10
  have p11 : (∑ i∈Finset.range 384,row07CofactorSlice i)=3394390425204672 := join row07CofactorSlice 352 32 3126812032732784 267578392471888 p10 row07Cofactor11
  have p12 : (∑ i∈Finset.range 416,row07CofactorSlice i)=3659171582860560 := join row07CofactorSlice 384 32 3394390425204672 264781157655888 p11 row07Cofactor12
  have p13 : (∑ i∈Finset.range 448,row07CofactorSlice i)=3921151422545504 := join row07CofactorSlice 416 32 3659171582860560 261979839684944 p12 row07Cofactor13
  have p14 : (∑ i∈Finset.range 480,row07CofactorSlice i)=4180325861104560 := join row07CofactorSlice 448 32 3921151422545504 259174438559056 p13 row07Cofactor14
  have p15 : (∑ i∈Finset.range 512,row07CofactorSlice i)=4436690815382784 := join row07CofactorSlice 480 32 4180325861104560 256364954278224 p14 row07Cofactor15
  have p16 : (∑ i∈Finset.range 544,row07CofactorSlice i)=4690242202225232 := join row07CofactorSlice 512 32 4436690815382784 253551386842448 p15 row07Cofactor16
  have p17 : (∑ i∈Finset.range 576,row07CofactorSlice i)=4940975938476960 := join row07CofactorSlice 544 32 4690242202225232 250733736251728 p16 row07Cofactor17
  have p18 : (∑ i∈Finset.range 608,row07CofactorSlice i)=5188887940983024 := join row07CofactorSlice 576 32 4940975938476960 247912002506064 p17 row07Cofactor18
  have p19 : (∑ i∈Finset.range 640,row07CofactorSlice i)=5433974126588480 := join row07CofactorSlice 608 32 5188887940983024 245086185605456 p18 row07Cofactor19
  have p20 : (∑ i∈Finset.range 672,row07CofactorSlice i)=5676230412138384 := join row07CofactorSlice 640 32 5433974126588480 242256285549904 p19 row07Cofactor20
  have p21 : (∑ i∈Finset.range 704,row07CofactorSlice i)=5915652714477792 := join row07CofactorSlice 672 32 5676230412138384 239422302339408 p20 row07Cofactor21
  have p22 : (∑ i∈Finset.range 736,row07CofactorSlice i)=6152236950451760 := join row07CofactorSlice 704 32 5915652714477792 236584235973968 p21 row07Cofactor22
  have p23 : (∑ i∈Finset.range 768,row07CofactorSlice i)=6385979752937337 := join row07CofactorSlice 736 32 6152236950451760 233742802485577 p22 row07Cofactor23
  have p24 : (∑ i∈Finset.range 774,row07CofactorSlice i)=6425868826489192 := join row07CofactorSlice 768 6 6385979752937337 39889073551855 p23 row07Cofactor24
  exact p24

private def plan7 : ExteriorPlan := ⟨2000,774,256,7,235,5122⟩

private theorem row07_endpoint : plan7.numeric 1048575 5510000 1482269 2097152 221406 8328 249216 := by
  unfold ExteriorPlan.numeric
  dsimp only
  rw [show plan7.weight 1482269 2097152 221406 8328=6344438843 by decide,
    show 6344438843-5510000=6338928843 by decide,
    show plan7.s=774 by rfl, show plan7.J=5122 by rfl,
    show 774-1=773 by decide, show 5122-4=5118 by decide]
  rw [fastShearCount_eq _ _ _ _ _ (by decide),fastShearCount_eq _ _ _ _ _ (by decide),
    row07Source_count,row07Cofactor_count]
  simp only [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private def row08SourceSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityShear 1048575 6346502919 774 5122 250709 k r

private theorem row08Source0 : (∑ i∈Finset.range 32,row08SourceSlice (0+i))=298760335660496 := by
  decide +kernel
private theorem row08Source1 : (∑ i∈Finset.range 32,row08SourceSlice (32+i))=296005843608016 := by
  decide +kernel
private theorem row08Source2 : (∑ i∈Finset.range 32,row08SourceSlice (64+i))=293247243939280 := by
  decide +kernel
private theorem row08Source3 : (∑ i∈Finset.range 32,row08SourceSlice (96+i))=290484536654288 := by
  decide +kernel
private theorem row08Source4 : (∑ i∈Finset.range 32,row08SourceSlice (128+i))=287717721753040 := by
  decide +kernel
private theorem row08Source5 : (∑ i∈Finset.range 32,row08SourceSlice (160+i))=284946799235536 := by
  decide +kernel
private theorem row08Source6 : (∑ i∈Finset.range 32,row08SourceSlice (192+i))=282171769101776 := by
  decide +kernel
private theorem row08Source7 : (∑ i∈Finset.range 32,row08SourceSlice (224+i))=279392631351760 := by
  decide +kernel
private theorem row08Source8 : (∑ i∈Finset.range 32,row08SourceSlice (256+i))=276609385985488 := by
  decide +kernel
private theorem row08Source9 : (∑ i∈Finset.range 32,row08SourceSlice (288+i))=273822033002960 := by
  decide +kernel
private theorem row08Source10 : (∑ i∈Finset.range 32,row08SourceSlice (320+i))=271030572404176 := by
  decide +kernel
private theorem row08Source11 : (∑ i∈Finset.range 32,row08SourceSlice (352+i))=268235004189136 := by
  decide +kernel
private theorem row08Source12 : (∑ i∈Finset.range 32,row08SourceSlice (384+i))=265435328357840 := by
  decide +kernel
private theorem row08Source13 : (∑ i∈Finset.range 32,row08SourceSlice (416+i))=262631544910288 := by
  decide +kernel
private theorem row08Source14 : (∑ i∈Finset.range 32,row08SourceSlice (448+i))=259823653846480 := by
  decide +kernel
private theorem row08Source15 : (∑ i∈Finset.range 32,row08SourceSlice (480+i))=257011655166416 := by
  decide +kernel
private theorem row08Source16 : (∑ i∈Finset.range 32,row08SourceSlice (512+i))=254195548870096 := by
  decide +kernel
private theorem row08Source17 : (∑ i∈Finset.range 32,row08SourceSlice (544+i))=251375334957520 := by
  decide +kernel
private theorem row08Source18 : (∑ i∈Finset.range 32,row08SourceSlice (576+i))=248551013428688 := by
  decide +kernel
private theorem row08Source19 : (∑ i∈Finset.range 32,row08SourceSlice (608+i))=245722584283600 := by
  decide +kernel
private theorem row08Source20 : (∑ i∈Finset.range 32,row08SourceSlice (640+i))=242890047522256 := by
  decide +kernel
private theorem row08Source21 : (∑ i∈Finset.range 32,row08SourceSlice (672+i))=240053403144656 := by
  decide +kernel
private theorem row08Source22 : (∑ i∈Finset.range 32,row08SourceSlice (704+i))=237212651150800 := by
  decide +kernel
private theorem row08Source23 : (∑ i∈Finset.range 32,row08SourceSlice (736+i))=234368326219573 := by
  decide +kernel
private theorem row08Source24 : (∑ i∈Finset.range 7,row08SourceSlice (768+i))=47259191477323 := by
  decide +kernel

private theorem row08Source_count : fastShearCount 1048575 6346502919 774 5122 250709=6448954160221488 := by
  have p0 : (∑ i∈Finset.range 32,row08SourceSlice i)=298760335660496 := by simpa only [Nat.zero_add] using row08Source0
  have p1 : (∑ i∈Finset.range 64,row08SourceSlice i)=594766179268512 := join row08SourceSlice 32 32 298760335660496 296005843608016 p0 row08Source1
  have p2 : (∑ i∈Finset.range 96,row08SourceSlice i)=888013423207792 := join row08SourceSlice 64 32 594766179268512 293247243939280 p1 row08Source2
  have p3 : (∑ i∈Finset.range 128,row08SourceSlice i)=1178497959862080 := join row08SourceSlice 96 32 888013423207792 290484536654288 p2 row08Source3
  have p4 : (∑ i∈Finset.range 160,row08SourceSlice i)=1466215681615120 := join row08SourceSlice 128 32 1178497959862080 287717721753040 p3 row08Source4
  have p5 : (∑ i∈Finset.range 192,row08SourceSlice i)=1751162480850656 := join row08SourceSlice 160 32 1466215681615120 284946799235536 p4 row08Source5
  have p6 : (∑ i∈Finset.range 224,row08SourceSlice i)=2033334249952432 := join row08SourceSlice 192 32 1751162480850656 282171769101776 p5 row08Source6
  have p7 : (∑ i∈Finset.range 256,row08SourceSlice i)=2312726881304192 := join row08SourceSlice 224 32 2033334249952432 279392631351760 p6 row08Source7
  have p8 : (∑ i∈Finset.range 288,row08SourceSlice i)=2589336267289680 := join row08SourceSlice 256 32 2312726881304192 276609385985488 p7 row08Source8
  have p9 : (∑ i∈Finset.range 320,row08SourceSlice i)=2863158300292640 := join row08SourceSlice 288 32 2589336267289680 273822033002960 p8 row08Source9
  have p10 : (∑ i∈Finset.range 352,row08SourceSlice i)=3134188872696816 := join row08SourceSlice 320 32 2863158300292640 271030572404176 p9 row08Source10
  have p11 : (∑ i∈Finset.range 384,row08SourceSlice i)=3402423876885952 := join row08SourceSlice 352 32 3134188872696816 268235004189136 p10 row08Source11
  have p12 : (∑ i∈Finset.range 416,row08SourceSlice i)=3667859205243792 := join row08SourceSlice 384 32 3402423876885952 265435328357840 p11 row08Source12
  have p13 : (∑ i∈Finset.range 448,row08SourceSlice i)=3930490750154080 := join row08SourceSlice 416 32 3667859205243792 262631544910288 p12 row08Source13
  have p14 : (∑ i∈Finset.range 480,row08SourceSlice i)=4190314404000560 := join row08SourceSlice 448 32 3930490750154080 259823653846480 p13 row08Source14
  have p15 : (∑ i∈Finset.range 512,row08SourceSlice i)=4447326059166976 := join row08SourceSlice 480 32 4190314404000560 257011655166416 p14 row08Source15
  have p16 : (∑ i∈Finset.range 544,row08SourceSlice i)=4701521608037072 := join row08SourceSlice 512 32 4447326059166976 254195548870096 p15 row08Source16
  have p17 : (∑ i∈Finset.range 576,row08SourceSlice i)=4952896942994592 := join row08SourceSlice 544 32 4701521608037072 251375334957520 p16 row08Source17
  have p18 : (∑ i∈Finset.range 608,row08SourceSlice i)=5201447956423280 := join row08SourceSlice 576 32 4952896942994592 248551013428688 p17 row08Source18
  have p19 : (∑ i∈Finset.range 640,row08SourceSlice i)=5447170540706880 := join row08SourceSlice 608 32 5201447956423280 245722584283600 p18 row08Source19
  have p20 : (∑ i∈Finset.range 672,row08SourceSlice i)=5690060588229136 := join row08SourceSlice 640 32 5447170540706880 242890047522256 p19 row08Source20
  have p21 : (∑ i∈Finset.range 704,row08SourceSlice i)=5930113991373792 := join row08SourceSlice 672 32 5690060588229136 240053403144656 p20 row08Source21
  have p22 : (∑ i∈Finset.range 736,row08SourceSlice i)=6167326642524592 := join row08SourceSlice 704 32 5930113991373792 237212651150800 p21 row08Source22
  have p23 : (∑ i∈Finset.range 768,row08SourceSlice i)=6401694968744165 := join row08SourceSlice 736 32 6167326642524592 234368326219573 p22 row08Source23
  have p24 : (∑ i∈Finset.range 775,row08SourceSlice i)=6448954160221488 := join row08SourceSlice 768 7 6401694968744165 47259191477323 p23 row08Source24
  exact p24

private def row08CofactorSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityShear 1048575 6340992919 773 5118 250709 k r

private theorem row08Cofactor0 : (∑ i∈Finset.range 32,row08CofactorSlice (0+i))=298247539229392 := by
  decide +kernel
private theorem row08Cofactor1 : (∑ i∈Finset.range 32,row08CofactorSlice (32+i))=295495194656464 := by
  decide +kernel
private theorem row08Cofactor2 : (∑ i∈Finset.range 32,row08CofactorSlice (64+i))=292738742467280 := by
  decide +kernel
private theorem row08Cofactor3 : (∑ i∈Finset.range 32,row08CofactorSlice (96+i))=289978182661840 := by
  decide +kernel
private theorem row08Cofactor4 : (∑ i∈Finset.range 32,row08CofactorSlice (128+i))=287213515240144 := by
  decide +kernel
private theorem row08Cofactor5 : (∑ i∈Finset.range 32,row08CofactorSlice (160+i))=284444740202192 := by
  decide +kernel
private theorem row08Cofactor6 : (∑ i∈Finset.range 32,row08CofactorSlice (192+i))=281671857547984 := by
  decide +kernel
private theorem row08Cofactor7 : (∑ i∈Finset.range 32,row08CofactorSlice (224+i))=278894867277520 := by
  decide +kernel
private theorem row08Cofactor8 : (∑ i∈Finset.range 32,row08CofactorSlice (256+i))=276113769390800 := by
  decide +kernel
private theorem row08Cofactor9 : (∑ i∈Finset.range 32,row08CofactorSlice (288+i))=273328563887824 := by
  decide +kernel
private theorem row08Cofactor10 : (∑ i∈Finset.range 32,row08CofactorSlice (320+i))=270539250768592 := by
  decide +kernel
private theorem row08Cofactor11 : (∑ i∈Finset.range 32,row08CofactorSlice (352+i))=267745830033104 := by
  decide +kernel
private theorem row08Cofactor12 : (∑ i∈Finset.range 32,row08CofactorSlice (384+i))=264948301681360 := by
  decide +kernel
private theorem row08Cofactor13 : (∑ i∈Finset.range 32,row08CofactorSlice (416+i))=262146665713360 := by
  decide +kernel
private theorem row08Cofactor14 : (∑ i∈Finset.range 32,row08CofactorSlice (448+i))=259340922129104 := by
  decide +kernel
private theorem row08Cofactor15 : (∑ i∈Finset.range 32,row08CofactorSlice (480+i))=256531070928592 := by
  decide +kernel
private theorem row08Cofactor16 : (∑ i∈Finset.range 32,row08CofactorSlice (512+i))=253717112111824 := by
  decide +kernel
private theorem row08Cofactor17 : (∑ i∈Finset.range 32,row08CofactorSlice (544+i))=250899045678800 := by
  decide +kernel
private theorem row08Cofactor18 : (∑ i∈Finset.range 32,row08CofactorSlice (576+i))=248076871629520 := by
  decide +kernel
private theorem row08Cofactor19 : (∑ i∈Finset.range 32,row08CofactorSlice (608+i))=245250589963984 := by
  decide +kernel
private theorem row08Cofactor20 : (∑ i∈Finset.range 32,row08CofactorSlice (640+i))=242420200682192 := by
  decide +kernel
private theorem row08Cofactor21 : (∑ i∈Finset.range 32,row08CofactorSlice (672+i))=239585703784144 := by
  decide +kernel
private theorem row08Cofactor22 : (∑ i∈Finset.range 32,row08CofactorSlice (704+i))=236747099269840 := by
  decide +kernel
private theorem row08Cofactor23 : (∑ i∈Finset.range 32,row08CofactorSlice (736+i))=233905023154754 := by
  decide +kernel
private theorem row08Cofactor24 : (∑ i∈Finset.range 6,row08CofactorSlice (768+i))=39916856490799 := by
  decide +kernel

private theorem row08Cofactor_count : fastShearCount 1048575 6340992919 773 5118 250709=6429897516581409 := by
  have p0 : (∑ i∈Finset.range 32,row08CofactorSlice i)=298247539229392 := by simpa only [Nat.zero_add] using row08Cofactor0
  have p1 : (∑ i∈Finset.range 64,row08CofactorSlice i)=593742733885856 := join row08CofactorSlice 32 32 298247539229392 295495194656464 p0 row08Cofactor1
  have p2 : (∑ i∈Finset.range 96,row08CofactorSlice i)=886481476353136 := join row08CofactorSlice 64 32 593742733885856 292738742467280 p1 row08Cofactor2
  have p3 : (∑ i∈Finset.range 128,row08CofactorSlice i)=1176459659014976 := join row08CofactorSlice 96 32 886481476353136 289978182661840 p2 row08Cofactor3
  have p4 : (∑ i∈Finset.range 160,row08CofactorSlice i)=1463673174255120 := join row08CofactorSlice 128 32 1176459659014976 287213515240144 p3 row08Cofactor4
  have p5 : (∑ i∈Finset.range 192,row08CofactorSlice i)=1748117914457312 := join row08CofactorSlice 160 32 1463673174255120 284444740202192 p4 row08Cofactor5
  have p6 : (∑ i∈Finset.range 224,row08CofactorSlice i)=2029789772005296 := join row08CofactorSlice 192 32 1748117914457312 281671857547984 p5 row08Cofactor6
  have p7 : (∑ i∈Finset.range 256,row08CofactorSlice i)=2308684639282816 := join row08CofactorSlice 224 32 2029789772005296 278894867277520 p6 row08Cofactor7
  have p8 : (∑ i∈Finset.range 288,row08CofactorSlice i)=2584798408673616 := join row08CofactorSlice 256 32 2308684639282816 276113769390800 p7 row08Cofactor8
  have p9 : (∑ i∈Finset.range 320,row08CofactorSlice i)=2858126972561440 := join row08CofactorSlice 288 32 2584798408673616 273328563887824 p8 row08Cofactor9
  have p10 : (∑ i∈Finset.range 352,row08CofactorSlice i)=3128666223330032 := join row08CofactorSlice 320 32 2858126972561440 270539250768592 p9 row08Cofactor10
  have p11 : (∑ i∈Finset.range 384,row08CofactorSlice i)=3396412053363136 := join row08CofactorSlice 352 32 3128666223330032 267745830033104 p10 row08Cofactor11
  have p12 : (∑ i∈Finset.range 416,row08CofactorSlice i)=3661360355044496 := join row08CofactorSlice 384 32 3396412053363136 264948301681360 p11 row08Cofactor12
  have p13 : (∑ i∈Finset.range 448,row08CofactorSlice i)=3923507020757856 := join row08CofactorSlice 416 32 3661360355044496 262146665713360 p12 row08Cofactor13
  have p14 : (∑ i∈Finset.range 480,row08CofactorSlice i)=4182847942886960 := join row08CofactorSlice 448 32 3923507020757856 259340922129104 p13 row08Cofactor14
  have p15 : (∑ i∈Finset.range 512,row08CofactorSlice i)=4439379013815552 := join row08CofactorSlice 480 32 4182847942886960 256531070928592 p14 row08Cofactor15
  have p16 : (∑ i∈Finset.range 544,row08CofactorSlice i)=4693096125927376 := join row08CofactorSlice 512 32 4439379013815552 253717112111824 p15 row08Cofactor16
  have p17 : (∑ i∈Finset.range 576,row08CofactorSlice i)=4943995171606176 := join row08CofactorSlice 544 32 4693096125927376 250899045678800 p16 row08Cofactor17
  have p18 : (∑ i∈Finset.range 608,row08CofactorSlice i)=5192072043235696 := join row08CofactorSlice 576 32 4943995171606176 248076871629520 p17 row08Cofactor18
  have p19 : (∑ i∈Finset.range 640,row08CofactorSlice i)=5437322633199680 := join row08CofactorSlice 608 32 5192072043235696 245250589963984 p18 row08Cofactor19
  have p20 : (∑ i∈Finset.range 672,row08CofactorSlice i)=5679742833881872 := join row08CofactorSlice 640 32 5437322633199680 242420200682192 p19 row08Cofactor20
  have p21 : (∑ i∈Finset.range 704,row08CofactorSlice i)=5919328537666016 := join row08CofactorSlice 672 32 5679742833881872 239585703784144 p20 row08Cofactor21
  have p22 : (∑ i∈Finset.range 736,row08CofactorSlice i)=6156075636935856 := join row08CofactorSlice 704 32 5919328537666016 236747099269840 p21 row08Cofactor22
  have p23 : (∑ i∈Finset.range 768,row08CofactorSlice i)=6389980660090610 := join row08CofactorSlice 736 32 6156075636935856 233905023154754 p22 row08Cofactor23
  have p24 : (∑ i∈Finset.range 774,row08CofactorSlice i)=6429897516581409 := join row08CofactorSlice 768 6 6389980660090610 39916856490799 p23 row08Cofactor24
  exact p24

private def plan8 : ExteriorPlan := ⟨2000,774,256,7,235,5122⟩

private theorem row08_endpoint : plan8.numeric 1048575 5510000 1482269 2097152 225884 8417 250709 := by
  unfold ExteriorPlan.numeric
  dsimp only
  rw [show plan8.weight 1482269 2097152 225884 8417=6346502919 by decide,
    show 6346502919-5510000=6340992919 by decide,
    show plan8.s=774 by rfl, show plan8.J=5122 by rfl,
    show 774-1=773 by decide, show 5122-4=5118 by decide]
  rw [fastShearCount_eq _ _ _ _ _ (by decide),fastShearCount_eq _ _ _ _ _ (by decide),
    row08Source_count,row08Cofactor_count]
  simp only [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private def row09SourceSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityShear 1048575 6347535185 774 5122 252201 k r

private theorem row09Source0 : (∑ i∈Finset.range 32,row09SourceSlice (0+i))=298844944369808 := by
  decide +kernel
private theorem row09Source1 : (∑ i∈Finset.range 32,row09SourceSlice (32+i))=296090427872400 := by
  decide +kernel
private theorem row09Source2 : (∑ i∈Finset.range 32,row09SourceSlice (64+i))=293331779313808 := by
  decide +kernel
private theorem row09Source3 : (∑ i∈Finset.range 32,row09SourceSlice (96+i))=290568998694032 := by
  decide +kernel
private theorem row09Source4 : (∑ i∈Finset.range 32,row09SourceSlice (128+i))=287802086013072 := by
  decide +kernel
private theorem row09Source5 : (∑ i∈Finset.range 32,row09SourceSlice (160+i))=285031041270928 := by
  decide +kernel
private theorem row09Source6 : (∑ i∈Finset.range 32,row09SourceSlice (192+i))=282255864467600 := by
  decide +kernel
private theorem row09Source7 : (∑ i∈Finset.range 32,row09SourceSlice (224+i))=279476555603088 := by
  decide +kernel
private theorem row09Source8 : (∑ i∈Finset.range 32,row09SourceSlice (256+i))=276693114677392 := by
  decide +kernel
private theorem row09Source9 : (∑ i∈Finset.range 32,row09SourceSlice (288+i))=273905541690512 := by
  decide +kernel
private theorem row09Source10 : (∑ i∈Finset.range 32,row09SourceSlice (320+i))=271113836642448 := by
  decide +kernel
private theorem row09Source11 : (∑ i∈Finset.range 32,row09SourceSlice (352+i))=268317999533200 := by
  decide +kernel
private theorem row09Source12 : (∑ i∈Finset.range 32,row09SourceSlice (384+i))=265518030362768 := by
  decide +kernel
private theorem row09Source13 : (∑ i∈Finset.range 32,row09SourceSlice (416+i))=262713929131152 := by
  decide +kernel
private theorem row09Source14 : (∑ i∈Finset.range 32,row09SourceSlice (448+i))=259905695838352 := by
  decide +kernel
private theorem row09Source15 : (∑ i∈Finset.range 32,row09SourceSlice (480+i))=257093330484368 := by
  decide +kernel
private theorem row09Source16 : (∑ i∈Finset.range 32,row09SourceSlice (512+i))=254276833069200 := by
  decide +kernel
private theorem row09Source17 : (∑ i∈Finset.range 32,row09SourceSlice (544+i))=251456203592848 := by
  decide +kernel
private theorem row09Source18 : (∑ i∈Finset.range 32,row09SourceSlice (576+i))=248631442055312 := by
  decide +kernel
private theorem row09Source19 : (∑ i∈Finset.range 32,row09SourceSlice (608+i))=245802548456592 := by
  decide +kernel
private theorem row09Source20 : (∑ i∈Finset.range 32,row09SourceSlice (640+i))=242969522796688 := by
  decide +kernel
private theorem row09Source21 : (∑ i∈Finset.range 32,row09SourceSlice (672+i))=240132365075600 := by
  decide +kernel
private theorem row09Source22 : (∑ i∈Finset.range 32,row09SourceSlice (704+i))=237291075293328 := by
  decide +kernel
private theorem row09Source23 : (∑ i∈Finset.range 32,row09SourceSlice (736+i))=234446195486782 := by
  decide +kernel
private theorem row09Source24 : (∑ i∈Finset.range 7,row09SourceSlice (768+i))=47274943288768 := by
  decide +kernel

private theorem row09Source_count : fastShearCount 1048575 6347535185 774 5122 252201=6450944305080046 := by
  have p0 : (∑ i∈Finset.range 32,row09SourceSlice i)=298844944369808 := by simpa only [Nat.zero_add] using row09Source0
  have p1 : (∑ i∈Finset.range 64,row09SourceSlice i)=594935372242208 := join row09SourceSlice 32 32 298844944369808 296090427872400 p0 row09Source1
  have p2 : (∑ i∈Finset.range 96,row09SourceSlice i)=888267151556016 := join row09SourceSlice 64 32 594935372242208 293331779313808 p1 row09Source2
  have p3 : (∑ i∈Finset.range 128,row09SourceSlice i)=1178836150250048 := join row09SourceSlice 96 32 888267151556016 290568998694032 p2 row09Source3
  have p4 : (∑ i∈Finset.range 160,row09SourceSlice i)=1466638236263120 := join row09SourceSlice 128 32 1178836150250048 287802086013072 p3 row09Source4
  have p5 : (∑ i∈Finset.range 192,row09SourceSlice i)=1751669277534048 := join row09SourceSlice 160 32 1466638236263120 285031041270928 p4 row09Source5
  have p6 : (∑ i∈Finset.range 224,row09SourceSlice i)=2033925142001648 := join row09SourceSlice 192 32 1751669277534048 282255864467600 p5 row09Source6
  have p7 : (∑ i∈Finset.range 256,row09SourceSlice i)=2313401697604736 := join row09SourceSlice 224 32 2033925142001648 279476555603088 p6 row09Source7
  have p8 : (∑ i∈Finset.range 288,row09SourceSlice i)=2590094812282128 := join row09SourceSlice 256 32 2313401697604736 276693114677392 p7 row09Source8
  have p9 : (∑ i∈Finset.range 320,row09SourceSlice i)=2864000353972640 := join row09SourceSlice 288 32 2590094812282128 273905541690512 p8 row09Source9
  have p10 : (∑ i∈Finset.range 352,row09SourceSlice i)=3135114190615088 := join row09SourceSlice 320 32 2864000353972640 271113836642448 p9 row09Source10
  have p11 : (∑ i∈Finset.range 384,row09SourceSlice i)=3403432190148288 := join row09SourceSlice 352 32 3135114190615088 268317999533200 p10 row09Source11
  have p12 : (∑ i∈Finset.range 416,row09SourceSlice i)=3668950220511056 := join row09SourceSlice 384 32 3403432190148288 265518030362768 p11 row09Source12
  have p13 : (∑ i∈Finset.range 448,row09SourceSlice i)=3931664149642208 := join row09SourceSlice 416 32 3668950220511056 262713929131152 p12 row09Source13
  have p14 : (∑ i∈Finset.range 480,row09SourceSlice i)=4191569845480560 := join row09SourceSlice 448 32 3931664149642208 259905695838352 p13 row09Source14
  have p15 : (∑ i∈Finset.range 512,row09SourceSlice i)=4448663175964928 := join row09SourceSlice 480 32 4191569845480560 257093330484368 p14 row09Source15
  have p16 : (∑ i∈Finset.range 544,row09SourceSlice i)=4702940009034128 := join row09SourceSlice 512 32 4448663175964928 254276833069200 p15 row09Source16
  have p17 : (∑ i∈Finset.range 576,row09SourceSlice i)=4954396212626976 := join row09SourceSlice 544 32 4702940009034128 251456203592848 p16 row09Source17
  have p18 : (∑ i∈Finset.range 608,row09SourceSlice i)=5203027654682288 := join row09SourceSlice 576 32 4954396212626976 248631442055312 p17 row09Source18
  have p19 : (∑ i∈Finset.range 640,row09SourceSlice i)=5448830203138880 := join row09SourceSlice 608 32 5203027654682288 245802548456592 p18 row09Source19
  have p20 : (∑ i∈Finset.range 672,row09SourceSlice i)=5691799725935568 := join row09SourceSlice 640 32 5448830203138880 242969522796688 p19 row09Source20
  have p21 : (∑ i∈Finset.range 704,row09SourceSlice i)=5931932091011168 := join row09SourceSlice 672 32 5691799725935568 240132365075600 p20 row09Source21
  have p22 : (∑ i∈Finset.range 736,row09SourceSlice i)=6169223166304496 := join row09SourceSlice 704 32 5931932091011168 237291075293328 p21 row09Source22
  have p23 : (∑ i∈Finset.range 768,row09SourceSlice i)=6403669361791278 := join row09SourceSlice 736 32 6169223166304496 234446195486782 p22 row09Source23
  have p24 : (∑ i∈Finset.range 775,row09SourceSlice i)=6450944305080046 := join row09SourceSlice 768 7 6403669361791278 47274943288768 p23 row09Source24
  exact p24

private def row09CofactorSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityShear 1048575 6342025185 773 5118 252201 k r

private theorem row09Cofactor0 : (∑ i∈Finset.range 32,row09CofactorSlice (0+i))=298332081873680 := by
  decide +kernel
private theorem row09Cofactor1 : (∑ i∈Finset.range 32,row09CofactorSlice (32+i))=295579712855824 := by
  decide +kernel
private theorem row09Cofactor2 : (∑ i∈Finset.range 32,row09CofactorSlice (64+i))=292823211776784 := by
  decide +kernel
private theorem row09Cofactor3 : (∑ i∈Finset.range 32,row09CofactorSlice (96+i))=290062578636560 := by
  decide +kernel
private theorem row09Cofactor4 : (∑ i∈Finset.range 32,row09CofactorSlice (128+i))=287297813435152 := by
  decide +kernel
private theorem row09Cofactor5 : (∑ i∈Finset.range 32,row09CofactorSlice (160+i))=284528916172560 := by
  decide +kernel
private theorem row09Cofactor6 : (∑ i∈Finset.range 32,row09CofactorSlice (192+i))=281755886848784 := by
  decide +kernel
private theorem row09Cofactor7 : (∑ i∈Finset.range 32,row09CofactorSlice (224+i))=278978725463824 := by
  decide +kernel
private theorem row09Cofactor8 : (∑ i∈Finset.range 32,row09CofactorSlice (256+i))=276197432017680 := by
  decide +kernel
private theorem row09Cofactor9 : (∑ i∈Finset.range 32,row09CofactorSlice (288+i))=273412006510352 := by
  decide +kernel
private theorem row09Cofactor10 : (∑ i∈Finset.range 32,row09CofactorSlice (320+i))=270622448941840 := by
  decide +kernel
private theorem row09Cofactor11 : (∑ i∈Finset.range 32,row09CofactorSlice (352+i))=267828759312144 := by
  decide +kernel
private theorem row09Cofactor12 : (∑ i∈Finset.range 32,row09CofactorSlice (384+i))=265030937621264 := by
  decide +kernel
private theorem row09Cofactor13 : (∑ i∈Finset.range 32,row09CofactorSlice (416+i))=262228983869200 := by
  decide +kernel
private theorem row09Cofactor14 : (∑ i∈Finset.range 32,row09CofactorSlice (448+i))=259422898055952 := by
  decide +kernel
private theorem row09Cofactor15 : (∑ i∈Finset.range 32,row09CofactorSlice (480+i))=256612680181520 := by
  decide +kernel
private theorem row09Cofactor16 : (∑ i∈Finset.range 32,row09CofactorSlice (512+i))=253798330245904 := by
  decide +kernel
private theorem row09Cofactor17 : (∑ i∈Finset.range 32,row09CofactorSlice (544+i))=250979848249104 := by
  decide +kernel
private theorem row09Cofactor18 : (∑ i∈Finset.range 32,row09CofactorSlice (576+i))=248157234191120 := by
  decide +kernel
private theorem row09Cofactor19 : (∑ i∈Finset.range 32,row09CofactorSlice (608+i))=245330488071952 := by
  decide +kernel
private theorem row09Cofactor20 : (∑ i∈Finset.range 32,row09CofactorSlice (640+i))=242499609891600 := by
  decide +kernel
private theorem row09Cofactor21 : (∑ i∈Finset.range 32,row09CofactorSlice (672+i))=239664599650064 := by
  decide +kernel
private theorem row09Cofactor22 : (∑ i∈Finset.range 32,row09CofactorSlice (704+i))=236825457347344 := by
  decide +kernel
private theorem row09Cofactor23 : (∑ i∈Finset.range 32,row09CofactorSlice (736+i))=233982827137545 := by
  decide +kernel
private theorem row09Cofactor24 : (∑ i∈Finset.range 6,row09CofactorSlice (768+i))=39930175257853 := by
  decide +kernel

private theorem row09Cofactor_count : fastShearCount 1048575 6342025185 773 5118 252201=6431883643615606 := by
  have p0 : (∑ i∈Finset.range 32,row09CofactorSlice i)=298332081873680 := by simpa only [Nat.zero_add] using row09Cofactor0
  have p1 : (∑ i∈Finset.range 64,row09CofactorSlice i)=593911794729504 := join row09CofactorSlice 32 32 298332081873680 295579712855824 p0 row09Cofactor1
  have p2 : (∑ i∈Finset.range 96,row09CofactorSlice i)=886735006506288 := join row09CofactorSlice 64 32 593911794729504 292823211776784 p1 row09Cofactor2
  have p3 : (∑ i∈Finset.range 128,row09CofactorSlice i)=1176797585142848 := join row09CofactorSlice 96 32 886735006506288 290062578636560 p2 row09Cofactor3
  have p4 : (∑ i∈Finset.range 160,row09CofactorSlice i)=1464095398578000 := join row09CofactorSlice 128 32 1176797585142848 287297813435152 p3 row09Cofactor4
  have p5 : (∑ i∈Finset.range 192,row09CofactorSlice i)=1748624314750560 := join row09CofactorSlice 160 32 1464095398578000 284528916172560 p4 row09Cofactor5
  have p6 : (∑ i∈Finset.range 224,row09CofactorSlice i)=2030380201599344 := join row09CofactorSlice 192 32 1748624314750560 281755886848784 p5 row09Cofactor6
  have p7 : (∑ i∈Finset.range 256,row09CofactorSlice i)=2309358927063168 := join row09CofactorSlice 224 32 2030380201599344 278978725463824 p6 row09Cofactor7
  have p8 : (∑ i∈Finset.range 288,row09CofactorSlice i)=2585556359080848 := join row09CofactorSlice 256 32 2309358927063168 276197432017680 p7 row09Cofactor8
  have p9 : (∑ i∈Finset.range 320,row09CofactorSlice i)=2858968365591200 := join row09CofactorSlice 288 32 2585556359080848 273412006510352 p8 row09Cofactor9
  have p10 : (∑ i∈Finset.range 352,row09CofactorSlice i)=3129590814533040 := join row09CofactorSlice 320 32 2858968365591200 270622448941840 p9 row09Cofactor10
  have p11 : (∑ i∈Finset.range 384,row09CofactorSlice i)=3397419573845184 := join row09CofactorSlice 352 32 3129590814533040 267828759312144 p10 row09Cofactor11
  have p12 : (∑ i∈Finset.range 416,row09CofactorSlice i)=3662450511466448 := join row09CofactorSlice 384 32 3397419573845184 265030937621264 p11 row09Cofactor12
  have p13 : (∑ i∈Finset.range 448,row09CofactorSlice i)=3924679495335648 := join row09CofactorSlice 416 32 3662450511466448 262228983869200 p12 row09Cofactor13
  have p14 : (∑ i∈Finset.range 480,row09CofactorSlice i)=4184102393391600 := join row09CofactorSlice 448 32 3924679495335648 259422898055952 p13 row09Cofactor14
  have p15 : (∑ i∈Finset.range 512,row09CofactorSlice i)=4440715073573120 := join row09CofactorSlice 480 32 4184102393391600 256612680181520 p14 row09Cofactor15
  have p16 : (∑ i∈Finset.range 544,row09CofactorSlice i)=4694513403819024 := join row09CofactorSlice 512 32 4440715073573120 253798330245904 p15 row09Cofactor16
  have p17 : (∑ i∈Finset.range 576,row09CofactorSlice i)=4945493252068128 := join row09CofactorSlice 544 32 4694513403819024 250979848249104 p16 row09Cofactor17
  have p18 : (∑ i∈Finset.range 608,row09CofactorSlice i)=5193650486259248 := join row09CofactorSlice 576 32 4945493252068128 248157234191120 p17 row09Cofactor18
  have p19 : (∑ i∈Finset.range 640,row09CofactorSlice i)=5438980974331200 := join row09CofactorSlice 608 32 5193650486259248 245330488071952 p18 row09Cofactor19
  have p20 : (∑ i∈Finset.range 672,row09CofactorSlice i)=5681480584222800 := join row09CofactorSlice 640 32 5438980974331200 242499609891600 p19 row09Cofactor20
  have p21 : (∑ i∈Finset.range 704,row09CofactorSlice i)=5921145183872864 := join row09CofactorSlice 672 32 5681480584222800 239664599650064 p20 row09Cofactor21
  have p22 : (∑ i∈Finset.range 736,row09CofactorSlice i)=6157970641220208 := join row09CofactorSlice 704 32 5921145183872864 236825457347344 p21 row09Cofactor22
  have p23 : (∑ i∈Finset.range 768,row09CofactorSlice i)=6391953468357753 := join row09CofactorSlice 736 32 6157970641220208 233982827137545 p22 row09Cofactor23
  have p24 : (∑ i∈Finset.range 774,row09CofactorSlice i)=6431883643615606 := join row09CofactorSlice 768 6 6391953468357753 39930175257853 p23 row09Cofactor24
  exact p24

private def plan9 : ExteriorPlan := ⟨2000,774,256,7,235,5122⟩

private theorem row09_endpoint : plan9.numeric 1048575 5510000 1482269 2097152 228123 8461 252201 := by
  unfold ExteriorPlan.numeric
  dsimp only
  rw [show plan9.weight 1482269 2097152 228123 8461=6347535185 by decide,
    show 6347535185-5510000=6342025185 by decide,
    show plan9.s=774 by rfl, show plan9.J=5122 by rfl,
    show 774-1=773 by decide, show 5122-4=5118 by decide]
  rw [fastShearCount_eq _ _ _ _ _ (by decide),fastShearCount_eq _ _ _ _ _ (by decide),
    row09Source_count,row09Cofactor_count]
  simp only [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private def row10SourceSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityShear 1048575 6371766273 822 5110 253694 k r

private theorem row10Source0 : (∑ i∈Finset.range 32,row10SourceSlice (0+i))=300640942075200 := by
  decide +kernel
private theorem row10Source1 : (∑ i∈Finset.range 32,row10SourceSlice (32+i))=297892843555136 := by
  decide +kernel
private theorem row10Source2 : (∑ i∈Finset.range 32,row10SourceSlice (64+i))=295140588512576 := by
  decide +kernel
private theorem row10Source3 : (∑ i∈Finset.range 32,row10SourceSlice (96+i))=292384176947520 := by
  decide +kernel
private theorem row10Source4 : (∑ i∈Finset.range 32,row10SourceSlice (128+i))=289623608859968 := by
  decide +kernel
private theorem row10Source5 : (∑ i∈Finset.range 32,row10SourceSlice (160+i))=286858884249920 := by
  decide +kernel
private theorem row10Source6 : (∑ i∈Finset.range 32,row10SourceSlice (192+i))=284090003117376 := by
  decide +kernel
private theorem row10Source7 : (∑ i∈Finset.range 32,row10SourceSlice (224+i))=281316965462336 := by
  decide +kernel
private theorem row10Source8 : (∑ i∈Finset.range 32,row10SourceSlice (256+i))=278539771284800 := by
  decide +kernel
private theorem row10Source9 : (∑ i∈Finset.range 32,row10SourceSlice (288+i))=275758420584768 := by
  decide +kernel
private theorem row10Source10 : (∑ i∈Finset.range 32,row10SourceSlice (320+i))=272972913362240 := by
  decide +kernel
private theorem row10Source11 : (∑ i∈Finset.range 32,row10SourceSlice (352+i))=270183249617216 := by
  decide +kernel
private theorem row10Source12 : (∑ i∈Finset.range 32,row10SourceSlice (384+i))=267389429349696 := by
  decide +kernel
private theorem row10Source13 : (∑ i∈Finset.range 32,row10SourceSlice (416+i))=264591452559680 := by
  decide +kernel
private theorem row10Source14 : (∑ i∈Finset.range 32,row10SourceSlice (448+i))=261789319247168 := by
  decide +kernel
private theorem row10Source15 : (∑ i∈Finset.range 32,row10SourceSlice (480+i))=258983029412160 := by
  decide +kernel
private theorem row10Source16 : (∑ i∈Finset.range 32,row10SourceSlice (512+i))=256172583054656 := by
  decide +kernel
private theorem row10Source17 : (∑ i∈Finset.range 32,row10SourceSlice (544+i))=253357980174656 := by
  decide +kernel
private theorem row10Source18 : (∑ i∈Finset.range 32,row10SourceSlice (576+i))=250539220772160 := by
  decide +kernel
private theorem row10Source19 : (∑ i∈Finset.range 32,row10SourceSlice (608+i))=247716304847168 := by
  decide +kernel
private theorem row10Source20 : (∑ i∈Finset.range 32,row10SourceSlice (640+i))=244889232399680 := by
  decide +kernel
private theorem row10Source21 : (∑ i∈Finset.range 32,row10SourceSlice (672+i))=242058003429696 := by
  decide +kernel
private theorem row10Source22 : (∑ i∈Finset.range 32,row10SourceSlice (704+i))=239222617937216 := by
  decide +kernel
private theorem row10Source23 : (∑ i∈Finset.range 32,row10SourceSlice (736+i))=236383075922240 := by
  decide +kernel
private theorem row10Source24 : (∑ i∈Finset.range 32,row10SourceSlice (768+i))=233540486245697 := by
  decide +kernel
private theorem row10Source25 : (∑ i∈Finset.range 23,row10SourceSlice (800+i))=162511062075235 := by
  decide +kernel

private theorem row10Source_count : fastShearCount 1048575 6371766273 822 5110 253694=6844546165056164 := by
  have p0 : (∑ i∈Finset.range 32,row10SourceSlice i)=300640942075200 := by simpa only [Nat.zero_add] using row10Source0
  have p1 : (∑ i∈Finset.range 64,row10SourceSlice i)=598533785630336 := join row10SourceSlice 32 32 300640942075200 297892843555136 p0 row10Source1
  have p2 : (∑ i∈Finset.range 96,row10SourceSlice i)=893674374142912 := join row10SourceSlice 64 32 598533785630336 295140588512576 p1 row10Source2
  have p3 : (∑ i∈Finset.range 128,row10SourceSlice i)=1186058551090432 := join row10SourceSlice 96 32 893674374142912 292384176947520 p2 row10Source3
  have p4 : (∑ i∈Finset.range 160,row10SourceSlice i)=1475682159950400 := join row10SourceSlice 128 32 1186058551090432 289623608859968 p3 row10Source4
  have p5 : (∑ i∈Finset.range 192,row10SourceSlice i)=1762541044200320 := join row10SourceSlice 160 32 1475682159950400 286858884249920 p4 row10Source5
  have p6 : (∑ i∈Finset.range 224,row10SourceSlice i)=2046631047317696 := join row10SourceSlice 192 32 1762541044200320 284090003117376 p5 row10Source6
  have p7 : (∑ i∈Finset.range 256,row10SourceSlice i)=2327948012780032 := join row10SourceSlice 224 32 2046631047317696 281316965462336 p6 row10Source7
  have p8 : (∑ i∈Finset.range 288,row10SourceSlice i)=2606487784064832 := join row10SourceSlice 256 32 2327948012780032 278539771284800 p7 row10Source8
  have p9 : (∑ i∈Finset.range 320,row10SourceSlice i)=2882246204649600 := join row10SourceSlice 288 32 2606487784064832 275758420584768 p8 row10Source9
  have p10 : (∑ i∈Finset.range 352,row10SourceSlice i)=3155219118011840 := join row10SourceSlice 320 32 2882246204649600 272972913362240 p9 row10Source10
  have p11 : (∑ i∈Finset.range 384,row10SourceSlice i)=3425402367629056 := join row10SourceSlice 352 32 3155219118011840 270183249617216 p10 row10Source11
  have p12 : (∑ i∈Finset.range 416,row10SourceSlice i)=3692791796978752 := join row10SourceSlice 384 32 3425402367629056 267389429349696 p11 row10Source12
  have p13 : (∑ i∈Finset.range 448,row10SourceSlice i)=3957383249538432 := join row10SourceSlice 416 32 3692791796978752 264591452559680 p12 row10Source13
  have p14 : (∑ i∈Finset.range 480,row10SourceSlice i)=4219172568785600 := join row10SourceSlice 448 32 3957383249538432 261789319247168 p13 row10Source14
  have p15 : (∑ i∈Finset.range 512,row10SourceSlice i)=4478155598197760 := join row10SourceSlice 480 32 4219172568785600 258983029412160 p14 row10Source15
  have p16 : (∑ i∈Finset.range 544,row10SourceSlice i)=4734328181252416 := join row10SourceSlice 512 32 4478155598197760 256172583054656 p15 row10Source16
  have p17 : (∑ i∈Finset.range 576,row10SourceSlice i)=4987686161427072 := join row10SourceSlice 544 32 4734328181252416 253357980174656 p16 row10Source17
  have p18 : (∑ i∈Finset.range 608,row10SourceSlice i)=5238225382199232 := join row10SourceSlice 576 32 4987686161427072 250539220772160 p17 row10Source18
  have p19 : (∑ i∈Finset.range 640,row10SourceSlice i)=5485941687046400 := join row10SourceSlice 608 32 5238225382199232 247716304847168 p18 row10Source19
  have p20 : (∑ i∈Finset.range 672,row10SourceSlice i)=5730830919446080 := join row10SourceSlice 640 32 5485941687046400 244889232399680 p19 row10Source20
  have p21 : (∑ i∈Finset.range 704,row10SourceSlice i)=5972888922875776 := join row10SourceSlice 672 32 5730830919446080 242058003429696 p20 row10Source21
  have p22 : (∑ i∈Finset.range 736,row10SourceSlice i)=6212111540812992 := join row10SourceSlice 704 32 5972888922875776 239222617937216 p21 row10Source22
  have p23 : (∑ i∈Finset.range 768,row10SourceSlice i)=6448494616735232 := join row10SourceSlice 736 32 6212111540812992 236383075922240 p22 row10Source23
  have p24 : (∑ i∈Finset.range 800,row10SourceSlice i)=6682035102980929 := join row10SourceSlice 768 32 6448494616735232 233540486245697 p23 row10Source24
  have p25 : (∑ i∈Finset.range 823,row10SourceSlice i)=6844546165056164 := join row10SourceSlice 800 23 6682035102980929 162511062075235 p24 row10Source25
  exact p25

private def row10CofactorSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityShear 1048575 6366256273 821 5106 253694 k r

private theorem row10Cofactor0 : (∑ i∈Finset.range 32,row10CofactorSlice (0+i))=300126781403840 := by
  decide +kernel
private theorem row10Cofactor1 : (∑ i∈Finset.range 32,row10CofactorSlice (32+i))=297380830363328 := by
  decide +kernel
private theorem row10Cofactor2 : (∑ i∈Finset.range 32,row10CofactorSlice (64+i))=294630722800320 := by
  decide +kernel
private theorem row10Cofactor3 : (∑ i∈Finset.range 32,row10CofactorSlice (96+i))=291876458714816 := by
  decide +kernel
private theorem row10Cofactor4 : (∑ i∈Finset.range 32,row10CofactorSlice (128+i))=289118038106816 := by
  decide +kernel
private theorem row10Cofactor5 : (∑ i∈Finset.range 32,row10CofactorSlice (160+i))=286355460976320 := by
  decide +kernel
private theorem row10Cofactor6 : (∑ i∈Finset.range 32,row10CofactorSlice (192+i))=283588727323328 := by
  decide +kernel
private theorem row10Cofactor7 : (∑ i∈Finset.range 32,row10CofactorSlice (224+i))=280817837147840 := by
  decide +kernel
private theorem row10Cofactor8 : (∑ i∈Finset.range 32,row10CofactorSlice (256+i))=278042790449856 := by
  decide +kernel
private theorem row10Cofactor9 : (∑ i∈Finset.range 32,row10CofactorSlice (288+i))=275263587229376 := by
  decide +kernel
private theorem row10Cofactor10 : (∑ i∈Finset.range 32,row10CofactorSlice (320+i))=272480227486400 := by
  decide +kernel
private theorem row10Cofactor11 : (∑ i∈Finset.range 32,row10CofactorSlice (352+i))=269692711220928 := by
  decide +kernel
private theorem row10Cofactor12 : (∑ i∈Finset.range 32,row10CofactorSlice (384+i))=266901038432960 := by
  decide +kernel
private theorem row10Cofactor13 : (∑ i∈Finset.range 32,row10CofactorSlice (416+i))=264105209122496 := by
  decide +kernel
private theorem row10Cofactor14 : (∑ i∈Finset.range 32,row10CofactorSlice (448+i))=261305223289536 := by
  decide +kernel
private theorem row10Cofactor15 : (∑ i∈Finset.range 32,row10CofactorSlice (480+i))=258501080934080 := by
  decide +kernel
private theorem row10Cofactor16 : (∑ i∈Finset.range 32,row10CofactorSlice (512+i))=255692782056128 := by
  decide +kernel
private theorem row10Cofactor17 : (∑ i∈Finset.range 32,row10CofactorSlice (544+i))=252880326655680 := by
  decide +kernel
private theorem row10Cofactor18 : (∑ i∈Finset.range 32,row10CofactorSlice (576+i))=250063714732736 := by
  decide +kernel
private theorem row10Cofactor19 : (∑ i∈Finset.range 32,row10CofactorSlice (608+i))=247242946287296 := by
  decide +kernel
private theorem row10Cofactor20 : (∑ i∈Finset.range 32,row10CofactorSlice (640+i))=244418021319360 := by
  decide +kernel
private theorem row10Cofactor21 : (∑ i∈Finset.range 32,row10CofactorSlice (672+i))=241588939828928 := by
  decide +kernel
private theorem row10Cofactor22 : (∑ i∈Finset.range 32,row10CofactorSlice (704+i))=238755701816000 := by
  decide +kernel
private theorem row10Cofactor23 : (∑ i∈Finset.range 32,row10CofactorSlice (736+i))=235918307280576 := by
  decide +kernel
private theorem row10Cofactor24 : (∑ i∈Finset.range 32,row10CofactorSlice (768+i))=233078027300794 := by
  decide +kernel
private theorem row10Cofactor25 : (∑ i∈Finset.range 22,row10CofactorSlice (800+i))=155008874206791 := by
  decide +kernel

private theorem row10Cofactor_count : fastShearCount 1048575 6366256273 821 5106 253694=6824834366486529 := by
  have p0 : (∑ i∈Finset.range 32,row10CofactorSlice i)=300126781403840 := by simpa only [Nat.zero_add] using row10Cofactor0
  have p1 : (∑ i∈Finset.range 64,row10CofactorSlice i)=597507611767168 := join row10CofactorSlice 32 32 300126781403840 297380830363328 p0 row10Cofactor1
  have p2 : (∑ i∈Finset.range 96,row10CofactorSlice i)=892138334567488 := join row10CofactorSlice 64 32 597507611767168 294630722800320 p1 row10Cofactor2
  have p3 : (∑ i∈Finset.range 128,row10CofactorSlice i)=1184014793282304 := join row10CofactorSlice 96 32 892138334567488 291876458714816 p2 row10Cofactor3
  have p4 : (∑ i∈Finset.range 160,row10CofactorSlice i)=1473132831389120 := join row10CofactorSlice 128 32 1184014793282304 289118038106816 p3 row10Cofactor4
  have p5 : (∑ i∈Finset.range 192,row10CofactorSlice i)=1759488292365440 := join row10CofactorSlice 160 32 1473132831389120 286355460976320 p4 row10Cofactor5
  have p6 : (∑ i∈Finset.range 224,row10CofactorSlice i)=2043077019688768 := join row10CofactorSlice 192 32 1759488292365440 283588727323328 p5 row10Cofactor6
  have p7 : (∑ i∈Finset.range 256,row10CofactorSlice i)=2323894856836608 := join row10CofactorSlice 224 32 2043077019688768 280817837147840 p6 row10Cofactor7
  have p8 : (∑ i∈Finset.range 288,row10CofactorSlice i)=2601937647286464 := join row10CofactorSlice 256 32 2323894856836608 278042790449856 p7 row10Cofactor8
  have p9 : (∑ i∈Finset.range 320,row10CofactorSlice i)=2877201234515840 := join row10CofactorSlice 288 32 2601937647286464 275263587229376 p8 row10Cofactor9
  have p10 : (∑ i∈Finset.range 352,row10CofactorSlice i)=3149681462002240 := join row10CofactorSlice 320 32 2877201234515840 272480227486400 p9 row10Cofactor10
  have p11 : (∑ i∈Finset.range 384,row10CofactorSlice i)=3419374173223168 := join row10CofactorSlice 352 32 3149681462002240 269692711220928 p10 row10Cofactor11
  have p12 : (∑ i∈Finset.range 416,row10CofactorSlice i)=3686275211656128 := join row10CofactorSlice 384 32 3419374173223168 266901038432960 p11 row10Cofactor12
  have p13 : (∑ i∈Finset.range 448,row10CofactorSlice i)=3950380420778624 := join row10CofactorSlice 416 32 3686275211656128 264105209122496 p12 row10Cofactor13
  have p14 : (∑ i∈Finset.range 480,row10CofactorSlice i)=4211685644068160 := join row10CofactorSlice 448 32 3950380420778624 261305223289536 p13 row10Cofactor14
  have p15 : (∑ i∈Finset.range 512,row10CofactorSlice i)=4470186725002240 := join row10CofactorSlice 480 32 4211685644068160 258501080934080 p14 row10Cofactor15
  have p16 : (∑ i∈Finset.range 544,row10CofactorSlice i)=4725879507058368 := join row10CofactorSlice 512 32 4470186725002240 255692782056128 p15 row10Cofactor16
  have p17 : (∑ i∈Finset.range 576,row10CofactorSlice i)=4978759833714048 := join row10CofactorSlice 544 32 4725879507058368 252880326655680 p16 row10Cofactor17
  have p18 : (∑ i∈Finset.range 608,row10CofactorSlice i)=5228823548446784 := join row10CofactorSlice 576 32 4978759833714048 250063714732736 p17 row10Cofactor18
  have p19 : (∑ i∈Finset.range 640,row10CofactorSlice i)=5476066494734080 := join row10CofactorSlice 608 32 5228823548446784 247242946287296 p18 row10Cofactor19
  have p20 : (∑ i∈Finset.range 672,row10CofactorSlice i)=5720484516053440 := join row10CofactorSlice 640 32 5476066494734080 244418021319360 p19 row10Cofactor20
  have p21 : (∑ i∈Finset.range 704,row10CofactorSlice i)=5962073455882368 := join row10CofactorSlice 672 32 5720484516053440 241588939828928 p20 row10Cofactor21
  have p22 : (∑ i∈Finset.range 736,row10CofactorSlice i)=6200829157698368 := join row10CofactorSlice 704 32 5962073455882368 238755701816000 p21 row10Cofactor22
  have p23 : (∑ i∈Finset.range 768,row10CofactorSlice i)=6436747464978944 := join row10CofactorSlice 736 32 6200829157698368 235918307280576 p22 row10Cofactor23
  have p24 : (∑ i∈Finset.range 800,row10CofactorSlice i)=6669825492279738 := join row10CofactorSlice 768 32 6436747464978944 233078027300794 p23 row10Cofactor24
  have p25 : (∑ i∈Finset.range 822,row10CofactorSlice i)=6824834366486529 := join row10CofactorSlice 800 22 6669825492279738 155008874206791 p24 row10Cofactor25
  exact p25

private def plan10 : ExteriorPlan := ⟨2000,822,264,10,265,5110⟩

private theorem row10_endpoint : plan10.numeric 1048575 5510000 1482269 2097152 230361 8505 253694 := by
  unfold ExteriorPlan.numeric
  dsimp only
  rw [show plan10.weight 1482269 2097152 230361 8505=6371766273 by decide,
    show 6371766273-5510000=6366256273 by decide,
    show plan10.s=822 by rfl, show plan10.J=5110 by rfl,
    show 822-1=821 by decide, show 5110-4=5106 by decide]
  rw [fastShearCount_eq _ _ _ _ _ (by decide),fastShearCount_eq _ _ _ _ _ (by decide),
    row10Source_count,row10Cofactor_count]
  simp only [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private def row11SourceSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityShear 1048575 6372931543 822 5110 255186 k r

private theorem row11Source0 : (∑ i∈Finset.range 32,row11SourceSlice (0+i))=300736229124544 := by
  decide +kernel
private theorem row11Source1 : (∑ i∈Finset.range 32,row11SourceSlice (32+i))=297988106159552 := by
  decide +kernel
private theorem row11Source2 : (∑ i∈Finset.range 32,row11SourceSlice (64+i))=295235802227136 := by
  decide +kernel
private theorem row11Source3 : (∑ i∈Finset.range 32,row11SourceSlice (96+i))=292479317327296 := by
  decide +kernel
private theorem row11Source4 : (∑ i∈Finset.range 32,row11SourceSlice (128+i))=289718651460032 := by
  decide +kernel
private theorem row11Source5 : (∑ i∈Finset.range 32,row11SourceSlice (160+i))=286953804625344 := by
  decide +kernel
private theorem row11Source6 : (∑ i∈Finset.range 32,row11SourceSlice (192+i))=284184776823232 := by
  decide +kernel
private theorem row11Source7 : (∑ i∈Finset.range 32,row11SourceSlice (224+i))=281411568053696 := by
  decide +kernel
private theorem row11Source8 : (∑ i∈Finset.range 32,row11SourceSlice (256+i))=278634178316736 := by
  decide +kernel
private theorem row11Source9 : (∑ i∈Finset.range 32,row11SourceSlice (288+i))=275852607612352 := by
  decide +kernel
private theorem row11Source10 : (∑ i∈Finset.range 32,row11SourceSlice (320+i))=273066855940544 := by
  decide +kernel
private theorem row11Source11 : (∑ i∈Finset.range 32,row11SourceSlice (352+i))=270276923301312 := by
  decide +kernel
private theorem row11Source12 : (∑ i∈Finset.range 32,row11SourceSlice (384+i))=267482809694656 := by
  decide +kernel
private theorem row11Source13 : (∑ i∈Finset.range 32,row11SourceSlice (416+i))=264684515120576 := by
  decide +kernel
private theorem row11Source14 : (∑ i∈Finset.range 32,row11SourceSlice (448+i))=261882039579072 := by
  decide +kernel
private theorem row11Source15 : (∑ i∈Finset.range 32,row11SourceSlice (480+i))=259075383070144 := by
  decide +kernel
private theorem row11Source16 : (∑ i∈Finset.range 32,row11SourceSlice (512+i))=256264545593792 := by
  decide +kernel
private theorem row11Source17 : (∑ i∈Finset.range 32,row11SourceSlice (544+i))=253449527150016 := by
  decide +kernel
private theorem row11Source18 : (∑ i∈Finset.range 32,row11SourceSlice (576+i))=250630327738816 := by
  decide +kernel
private theorem row11Source19 : (∑ i∈Finset.range 32,row11SourceSlice (608+i))=247806947360192 := by
  decide +kernel
private theorem row11Source20 : (∑ i∈Finset.range 32,row11SourceSlice (640+i))=244979386014144 := by
  decide +kernel
private theorem row11Source21 : (∑ i∈Finset.range 32,row11SourceSlice (672+i))=242147643700672 := by
  decide +kernel
private theorem row11Source22 : (∑ i∈Finset.range 32,row11SourceSlice (704+i))=239311720419776 := by
  decide +kernel
private theorem row11Source23 : (∑ i∈Finset.range 32,row11SourceSlice (736+i))=236471616171456 := by
  decide +kernel
private theorem row11Source24 : (∑ i∈Finset.range 32,row11SourceSlice (768+i))=233628440618750 := by
  decide +kernel
private theorem row11Source25 : (∑ i∈Finset.range 23,row11SourceSlice (800+i))=162572548012538 := by
  decide +kernel

private theorem row11Source_count : fastShearCount 1048575 6372931543 822 5110 255186=6846926271216376 := by
  have p0 : (∑ i∈Finset.range 32,row11SourceSlice i)=300736229124544 := by simpa only [Nat.zero_add] using row11Source0
  have p1 : (∑ i∈Finset.range 64,row11SourceSlice i)=598724335284096 := join row11SourceSlice 32 32 300736229124544 297988106159552 p0 row11Source1
  have p2 : (∑ i∈Finset.range 96,row11SourceSlice i)=893960137511232 := join row11SourceSlice 64 32 598724335284096 295235802227136 p1 row11Source2
  have p3 : (∑ i∈Finset.range 128,row11SourceSlice i)=1186439454838528 := join row11SourceSlice 96 32 893960137511232 292479317327296 p2 row11Source3
  have p4 : (∑ i∈Finset.range 160,row11SourceSlice i)=1476158106298560 := join row11SourceSlice 128 32 1186439454838528 289718651460032 p3 row11Source4
  have p5 : (∑ i∈Finset.range 192,row11SourceSlice i)=1763111910923904 := join row11SourceSlice 160 32 1476158106298560 286953804625344 p4 row11Source5
  have p6 : (∑ i∈Finset.range 224,row11SourceSlice i)=2047296687747136 := join row11SourceSlice 192 32 1763111910923904 284184776823232 p5 row11Source6
  have p7 : (∑ i∈Finset.range 256,row11SourceSlice i)=2328708255800832 := join row11SourceSlice 224 32 2047296687747136 281411568053696 p6 row11Source7
  have p8 : (∑ i∈Finset.range 288,row11SourceSlice i)=2607342434117568 := join row11SourceSlice 256 32 2328708255800832 278634178316736 p7 row11Source8
  have p9 : (∑ i∈Finset.range 320,row11SourceSlice i)=2883195041729920 := join row11SourceSlice 288 32 2607342434117568 275852607612352 p8 row11Source9
  have p10 : (∑ i∈Finset.range 352,row11SourceSlice i)=3156261897670464 := join row11SourceSlice 320 32 2883195041729920 273066855940544 p9 row11Source10
  have p11 : (∑ i∈Finset.range 384,row11SourceSlice i)=3426538820971776 := join row11SourceSlice 352 32 3156261897670464 270276923301312 p10 row11Source11
  have p12 : (∑ i∈Finset.range 416,row11SourceSlice i)=3694021630666432 := join row11SourceSlice 384 32 3426538820971776 267482809694656 p11 row11Source12
  have p13 : (∑ i∈Finset.range 448,row11SourceSlice i)=3958706145787008 := join row11SourceSlice 416 32 3694021630666432 264684515120576 p12 row11Source13
  have p14 : (∑ i∈Finset.range 480,row11SourceSlice i)=4220588185366080 := join row11SourceSlice 448 32 3958706145787008 261882039579072 p13 row11Source14
  have p15 : (∑ i∈Finset.range 512,row11SourceSlice i)=4479663568436224 := join row11SourceSlice 480 32 4220588185366080 259075383070144 p14 row11Source15
  have p16 : (∑ i∈Finset.range 544,row11SourceSlice i)=4735928114030016 := join row11SourceSlice 512 32 4479663568436224 256264545593792 p15 row11Source16
  have p17 : (∑ i∈Finset.range 576,row11SourceSlice i)=4989377641180032 := join row11SourceSlice 544 32 4735928114030016 253449527150016 p16 row11Source17
  have p18 : (∑ i∈Finset.range 608,row11SourceSlice i)=5240007968918848 := join row11SourceSlice 576 32 4989377641180032 250630327738816 p17 row11Source18
  have p19 : (∑ i∈Finset.range 640,row11SourceSlice i)=5487814916279040 := join row11SourceSlice 608 32 5240007968918848 247806947360192 p18 row11Source19
  have p20 : (∑ i∈Finset.range 672,row11SourceSlice i)=5732794302293184 := join row11SourceSlice 640 32 5487814916279040 244979386014144 p19 row11Source20
  have p21 : (∑ i∈Finset.range 704,row11SourceSlice i)=5974941945993856 := join row11SourceSlice 672 32 5732794302293184 242147643700672 p20 row11Source21
  have p22 : (∑ i∈Finset.range 736,row11SourceSlice i)=6214253666413632 := join row11SourceSlice 704 32 5974941945993856 239311720419776 p21 row11Source22
  have p23 : (∑ i∈Finset.range 768,row11SourceSlice i)=6450725282585088 := join row11SourceSlice 736 32 6214253666413632 236471616171456 p22 row11Source23
  have p24 : (∑ i∈Finset.range 800,row11SourceSlice i)=6684353723203838 := join row11SourceSlice 768 32 6450725282585088 233628440618750 p23 row11Source24
  have p25 : (∑ i∈Finset.range 823,row11SourceSlice i)=6846926271216376 := join row11SourceSlice 800 23 6684353723203838 162572548012538 p24 row11Source25
  exact p25

private def row11CofactorSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityShear 1048575 6367421543 821 5106 255186 k r

private theorem row11Cofactor0 : (∑ i∈Finset.range 32,row11CofactorSlice (0+i))=300221993875904 := by
  decide +kernel
private theorem row11Cofactor1 : (∑ i∈Finset.range 32,row11CofactorSlice (32+i))=297476018390464 := by
  decide +kernel
private theorem row11Cofactor2 : (∑ i∈Finset.range 32,row11CofactorSlice (64+i))=294725861937600 := by
  decide +kernel
private theorem row11Cofactor3 : (∑ i∈Finset.range 32,row11CofactorSlice (96+i))=291971524517312 := by
  decide +kernel
private theorem row11Cofactor4 : (∑ i∈Finset.range 32,row11CofactorSlice (128+i))=289213006129600 := by
  decide +kernel
private theorem row11Cofactor5 : (∑ i∈Finset.range 32,row11CofactorSlice (160+i))=286450306774464 := by
  decide +kernel
private theorem row11Cofactor6 : (∑ i∈Finset.range 32,row11CofactorSlice (192+i))=283683426451904 := by
  decide +kernel
private theorem row11Cofactor7 : (∑ i∈Finset.range 32,row11CofactorSlice (224+i))=280912365161920 := by
  decide +kernel
private theorem row11Cofactor8 : (∑ i∈Finset.range 32,row11CofactorSlice (256+i))=278137122904512 := by
  decide +kernel
private theorem row11Cofactor9 : (∑ i∈Finset.range 32,row11CofactorSlice (288+i))=275357699679680 := by
  decide +kernel
private theorem row11Cofactor10 : (∑ i∈Finset.range 32,row11CofactorSlice (320+i))=272574095487424 := by
  decide +kernel
private theorem row11Cofactor11 : (∑ i∈Finset.range 32,row11CofactorSlice (352+i))=269786310327744 := by
  decide +kernel
private theorem row11Cofactor12 : (∑ i∈Finset.range 32,row11CofactorSlice (384+i))=266994344200640 := by
  decide +kernel
private theorem row11Cofactor13 : (∑ i∈Finset.range 32,row11CofactorSlice (416+i))=264198197106112 := by
  decide +kernel
private theorem row11Cofactor14 : (∑ i∈Finset.range 32,row11CofactorSlice (448+i))=261397869044160 := by
  decide +kernel
private theorem row11Cofactor15 : (∑ i∈Finset.range 32,row11CofactorSlice (480+i))=258593360014784 := by
  decide +kernel
private theorem row11Cofactor16 : (∑ i∈Finset.range 32,row11CofactorSlice (512+i))=255784670017984 := by
  decide +kernel
private theorem row11Cofactor17 : (∑ i∈Finset.range 32,row11CofactorSlice (544+i))=252971799053760 := by
  decide +kernel
private theorem row11Cofactor18 : (∑ i∈Finset.range 32,row11CofactorSlice (576+i))=250154747122112 := by
  decide +kernel
private theorem row11Cofactor19 : (∑ i∈Finset.range 32,row11CofactorSlice (608+i))=247333514223040 := by
  decide +kernel
private theorem row11Cofactor20 : (∑ i∈Finset.range 32,row11CofactorSlice (640+i))=244508100356544 := by
  decide +kernel
private theorem row11Cofactor21 : (∑ i∈Finset.range 32,row11CofactorSlice (672+i))=241678505522624 := by
  decide +kernel
private theorem row11Cofactor22 : (∑ i∈Finset.range 32,row11CofactorSlice (704+i))=238844729721280 := by
  decide +kernel
private theorem row11Cofactor23 : (∑ i∈Finset.range 32,row11CofactorSlice (736+i))=236006772952512 := by
  decide +kernel
private theorem row11Cofactor24 : (∑ i∈Finset.range 32,row11CofactorSlice (768+i))=233165907047133 := by
  decide +kernel
private theorem row11Cofactor25 : (∑ i∈Finset.range 22,row11CofactorSlice (800+i))=155067583547437 := by
  decide +kernel

private theorem row11Cofactor_count : fastShearCount 1048575 6367421543 821 5106 255186=6827209831568650 := by
  have p0 : (∑ i∈Finset.range 32,row11CofactorSlice i)=300221993875904 := by simpa only [Nat.zero_add] using row11Cofactor0
  have p1 : (∑ i∈Finset.range 64,row11CofactorSlice i)=597698012266368 := join row11CofactorSlice 32 32 300221993875904 297476018390464 p0 row11Cofactor1
  have p2 : (∑ i∈Finset.range 96,row11CofactorSlice i)=892423874203968 := join row11CofactorSlice 64 32 597698012266368 294725861937600 p1 row11Cofactor2
  have p3 : (∑ i∈Finset.range 128,row11CofactorSlice i)=1184395398721280 := join row11CofactorSlice 96 32 892423874203968 291971524517312 p2 row11Cofactor3
  have p4 : (∑ i∈Finset.range 160,row11CofactorSlice i)=1473608404850880 := join row11CofactorSlice 128 32 1184395398721280 289213006129600 p3 row11Cofactor4
  have p5 : (∑ i∈Finset.range 192,row11CofactorSlice i)=1760058711625344 := join row11CofactorSlice 160 32 1473608404850880 286450306774464 p4 row11Cofactor5
  have p6 : (∑ i∈Finset.range 224,row11CofactorSlice i)=2043742138077248 := join row11CofactorSlice 192 32 1760058711625344 283683426451904 p5 row11Cofactor6
  have p7 : (∑ i∈Finset.range 256,row11CofactorSlice i)=2324654503239168 := join row11CofactorSlice 224 32 2043742138077248 280912365161920 p6 row11Cofactor7
  have p8 : (∑ i∈Finset.range 288,row11CofactorSlice i)=2602791626143680 := join row11CofactorSlice 256 32 2324654503239168 278137122904512 p7 row11Cofactor8
  have p9 : (∑ i∈Finset.range 320,row11CofactorSlice i)=2878149325823360 := join row11CofactorSlice 288 32 2602791626143680 275357699679680 p8 row11Cofactor9
  have p10 : (∑ i∈Finset.range 352,row11CofactorSlice i)=3150723421310784 := join row11CofactorSlice 320 32 2878149325823360 272574095487424 p9 row11Cofactor10
  have p11 : (∑ i∈Finset.range 384,row11CofactorSlice i)=3420509731638528 := join row11CofactorSlice 352 32 3150723421310784 269786310327744 p10 row11Cofactor11
  have p12 : (∑ i∈Finset.range 416,row11CofactorSlice i)=3687504075839168 := join row11CofactorSlice 384 32 3420509731638528 266994344200640 p11 row11Cofactor12
  have p13 : (∑ i∈Finset.range 448,row11CofactorSlice i)=3951702272945280 := join row11CofactorSlice 416 32 3687504075839168 264198197106112 p12 row11Cofactor13
  have p14 : (∑ i∈Finset.range 480,row11CofactorSlice i)=4213100141989440 := join row11CofactorSlice 448 32 3951702272945280 261397869044160 p13 row11Cofactor14
  have p15 : (∑ i∈Finset.range 512,row11CofactorSlice i)=4471693502004224 := join row11CofactorSlice 480 32 4213100141989440 258593360014784 p14 row11Cofactor15
  have p16 : (∑ i∈Finset.range 544,row11CofactorSlice i)=4727478172022208 := join row11CofactorSlice 512 32 4471693502004224 255784670017984 p15 row11Cofactor16
  have p17 : (∑ i∈Finset.range 576,row11CofactorSlice i)=4980449971075968 := join row11CofactorSlice 544 32 4727478172022208 252971799053760 p16 row11Cofactor17
  have p18 : (∑ i∈Finset.range 608,row11CofactorSlice i)=5230604718198080 := join row11CofactorSlice 576 32 4980449971075968 250154747122112 p17 row11Cofactor18
  have p19 : (∑ i∈Finset.range 640,row11CofactorSlice i)=5477938232421120 := join row11CofactorSlice 608 32 5230604718198080 247333514223040 p18 row11Cofactor19
  have p20 : (∑ i∈Finset.range 672,row11CofactorSlice i)=5722446332777664 := join row11CofactorSlice 640 32 5477938232421120 244508100356544 p19 row11Cofactor20
  have p21 : (∑ i∈Finset.range 704,row11CofactorSlice i)=5964124838300288 := join row11CofactorSlice 672 32 5722446332777664 241678505522624 p20 row11Cofactor21
  have p22 : (∑ i∈Finset.range 736,row11CofactorSlice i)=6202969568021568 := join row11CofactorSlice 704 32 5964124838300288 238844729721280 p21 row11Cofactor22
  have p23 : (∑ i∈Finset.range 768,row11CofactorSlice i)=6438976340974080 := join row11CofactorSlice 736 32 6202969568021568 236006772952512 p22 row11Cofactor23
  have p24 : (∑ i∈Finset.range 800,row11CofactorSlice i)=6672142248021213 := join row11CofactorSlice 768 32 6438976340974080 233165907047133 p23 row11Cofactor24
  have p25 : (∑ i∈Finset.range 822,row11CofactorSlice i)=6827209831568650 := join row11CofactorSlice 800 22 6672142248021213 155067583547437 p24 row11Cofactor25
  exact p25

private def plan11 : ExteriorPlan := ⟨2000,822,264,10,265,5110⟩

private theorem row11_endpoint : plan11.numeric 1048575 5510000 1482269 2097152 232601 8548 255186 := by
  unfold ExteriorPlan.numeric
  dsimp only
  rw [show plan11.weight 1482269 2097152 232601 8548=6372931543 by decide,
    show 6372931543-5510000=6367421543 by decide,
    show plan11.s=822 by rfl, show plan11.J=5110 by rfl,
    show 822-1=821 by decide, show 5110-4=5106 by decide]
  rw [fastShearCount_eq _ _ _ _ _ (by decide),fastShearCount_eq _ _ _ _ _ (by decide),
    row11Source_count,row11Cofactor_count]
  simp only [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private def row12SourceSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityShear 1048575 6374095243 822 5110 256679 k r

private theorem row12Source0 : (∑ i∈Finset.range 32,row12SourceSlice (0+i))=300831387782848 := by
  decide +kernel
private theorem row12Source1 : (∑ i∈Finset.range 32,row12SourceSlice (32+i))=298083240356544 := by
  decide +kernel
private theorem row12Source2 : (∑ i∈Finset.range 32,row12SourceSlice (64+i))=295330887501504 := by
  decide +kernel
private theorem row12Source3 : (∑ i∈Finset.range 32,row12SourceSlice (96+i))=292574329217728 := by
  decide +kernel
private theorem row12Source4 : (∑ i∈Finset.range 32,row12SourceSlice (128+i))=289813565505216 := by
  decide +kernel
private theorem row12Source5 : (∑ i∈Finset.range 32,row12SourceSlice (160+i))=287048596363968 := by
  decide +kernel
private theorem row12Source6 : (∑ i∈Finset.range 32,row12SourceSlice (192+i))=284279421793984 := by
  decide +kernel
private theorem row12Source7 : (∑ i∈Finset.range 32,row12SourceSlice (224+i))=281506041795264 := by
  decide +kernel
private theorem row12Source8 : (∑ i∈Finset.range 32,row12SourceSlice (256+i))=278728456367808 := by
  decide +kernel
private theorem row12Source9 : (∑ i∈Finset.range 32,row12SourceSlice (288+i))=275946665511616 := by
  decide +kernel
private theorem row12Source10 : (∑ i∈Finset.range 32,row12SourceSlice (320+i))=273160669226688 := by
  decide +kernel
private theorem row12Source11 : (∑ i∈Finset.range 32,row12SourceSlice (352+i))=270370467513024 := by
  decide +kernel
private theorem row12Source12 : (∑ i∈Finset.range 32,row12SourceSlice (384+i))=267576060370624 := by
  decide +kernel
private theorem row12Source13 : (∑ i∈Finset.range 32,row12SourceSlice (416+i))=264777447799488 := by
  decide +kernel
private theorem row12Source14 : (∑ i∈Finset.range 32,row12SourceSlice (448+i))=261974629799616 := by
  decide +kernel
private theorem row12Source15 : (∑ i∈Finset.range 32,row12SourceSlice (480+i))=259167606371008 := by
  decide +kernel
private theorem row12Source16 : (∑ i∈Finset.range 32,row12SourceSlice (512+i))=256356377513664 := by
  decide +kernel
private theorem row12Source17 : (∑ i∈Finset.range 32,row12SourceSlice (544+i))=253540943227584 := by
  decide +kernel
private theorem row12Source18 : (∑ i∈Finset.range 32,row12SourceSlice (576+i))=250721303512768 := by
  decide +kernel
private theorem row12Source19 : (∑ i∈Finset.range 32,row12SourceSlice (608+i))=247897458369216 := by
  decide +kernel
private theorem row12Source20 : (∑ i∈Finset.range 32,row12SourceSlice (640+i))=245069407796928 := by
  decide +kernel
private theorem row12Source21 : (∑ i∈Finset.range 32,row12SourceSlice (672+i))=242237151795904 := by
  decide +kernel
private theorem row12Source22 : (∑ i∈Finset.range 32,row12SourceSlice (704+i))=239400690366144 := by
  decide +kernel
private theorem row12Source23 : (∑ i∈Finset.range 32,row12SourceSlice (736+i))=236560023507648 := by
  decide +kernel
private theorem row12Source24 : (∑ i∈Finset.range 32,row12SourceSlice (768+i))=233716261957637 := by
  decide +kernel
private theorem row12Source25 : (∑ i∈Finset.range 23,row12SourceSlice (800+i))=162633940845760 := by
  decide +kernel

private theorem row12Source_count : fastShearCount 1048575 6374095243 822 5110 256679=6849303032170181 := by
  have p0 : (∑ i∈Finset.range 32,row12SourceSlice i)=300831387782848 := by simpa only [Nat.zero_add] using row12Source0
  have p1 : (∑ i∈Finset.range 64,row12SourceSlice i)=598914628139392 := join row12SourceSlice 32 32 300831387782848 298083240356544 p0 row12Source1
  have p2 : (∑ i∈Finset.range 96,row12SourceSlice i)=894245515640896 := join row12SourceSlice 64 32 598914628139392 295330887501504 p1 row12Source2
  have p3 : (∑ i∈Finset.range 128,row12SourceSlice i)=1186819844858624 := join row12SourceSlice 96 32 894245515640896 292574329217728 p2 row12Source3
  have p4 : (∑ i∈Finset.range 160,row12SourceSlice i)=1476633410363840 := join row12SourceSlice 128 32 1186819844858624 289813565505216 p3 row12Source4
  have p5 : (∑ i∈Finset.range 192,row12SourceSlice i)=1763682006727808 := join row12SourceSlice 160 32 1476633410363840 287048596363968 p4 row12Source5
  have p6 : (∑ i∈Finset.range 224,row12SourceSlice i)=2047961428521792 := join row12SourceSlice 192 32 1763682006727808 284279421793984 p5 row12Source6
  have p7 : (∑ i∈Finset.range 256,row12SourceSlice i)=2329467470317056 := join row12SourceSlice 224 32 2047961428521792 281506041795264 p6 row12Source7
  have p8 : (∑ i∈Finset.range 288,row12SourceSlice i)=2608195926684864 := join row12SourceSlice 256 32 2329467470317056 278728456367808 p7 row12Source8
  have p9 : (∑ i∈Finset.range 320,row12SourceSlice i)=2884142592196480 := join row12SourceSlice 288 32 2608195926684864 275946665511616 p8 row12Source9
  have p10 : (∑ i∈Finset.range 352,row12SourceSlice i)=3157303261423168 := join row12SourceSlice 320 32 2884142592196480 273160669226688 p9 row12Source10
  have p11 : (∑ i∈Finset.range 384,row12SourceSlice i)=3427673728936192 := join row12SourceSlice 352 32 3157303261423168 270370467513024 p10 row12Source11
  have p12 : (∑ i∈Finset.range 416,row12SourceSlice i)=3695249789306816 := join row12SourceSlice 384 32 3427673728936192 267576060370624 p11 row12Source12
  have p13 : (∑ i∈Finset.range 448,row12SourceSlice i)=3960027237106304 := join row12SourceSlice 416 32 3695249789306816 264777447799488 p12 row12Source13
  have p14 : (∑ i∈Finset.range 480,row12SourceSlice i)=4222001866905920 := join row12SourceSlice 448 32 3960027237106304 261974629799616 p13 row12Source14
  have p15 : (∑ i∈Finset.range 512,row12SourceSlice i)=4481169473276928 := join row12SourceSlice 480 32 4222001866905920 259167606371008 p14 row12Source15
  have p16 : (∑ i∈Finset.range 544,row12SourceSlice i)=4737525850790592 := join row12SourceSlice 512 32 4481169473276928 256356377513664 p15 row12Source16
  have p17 : (∑ i∈Finset.range 576,row12SourceSlice i)=4991066794018176 := join row12SourceSlice 544 32 4737525850790592 253540943227584 p16 row12Source17
  have p18 : (∑ i∈Finset.range 608,row12SourceSlice i)=5241788097530944 := join row12SourceSlice 576 32 4991066794018176 250721303512768 p17 row12Source18
  have p19 : (∑ i∈Finset.range 640,row12SourceSlice i)=5489685555900160 := join row12SourceSlice 608 32 5241788097530944 247897458369216 p18 row12Source19
  have p20 : (∑ i∈Finset.range 672,row12SourceSlice i)=5734754963697088 := join row12SourceSlice 640 32 5489685555900160 245069407796928 p19 row12Source20
  have p21 : (∑ i∈Finset.range 704,row12SourceSlice i)=5976992115492992 := join row12SourceSlice 672 32 5734754963697088 242237151795904 p20 row12Source21
  have p22 : (∑ i∈Finset.range 736,row12SourceSlice i)=6216392805859136 := join row12SourceSlice 704 32 5976992115492992 239400690366144 p21 row12Source22
  have p23 : (∑ i∈Finset.range 768,row12SourceSlice i)=6452952829366784 := join row12SourceSlice 736 32 6216392805859136 236560023507648 p22 row12Source23
  have p24 : (∑ i∈Finset.range 800,row12SourceSlice i)=6686669091324421 := join row12SourceSlice 768 32 6452952829366784 233716261957637 p23 row12Source24
  have p25 : (∑ i∈Finset.range 823,row12SourceSlice i)=6849303032170181 := join row12SourceSlice 800 23 6686669091324421 162633940845760 p24 row12Source25
  exact p25

private def row12CofactorSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityShear 1048575 6368585243 821 5106 256679 k r

private theorem row12Cofactor0 : (∑ i∈Finset.range 32,row12CofactorSlice (0+i))=300317078057408 := by
  decide +kernel
private theorem row12Cofactor1 : (∑ i∈Finset.range 32,row12CofactorSlice (32+i))=297571078110656 := by
  decide +kernel
private theorem row12Cofactor2 : (∑ i∈Finset.range 32,row12CofactorSlice (64+i))=294820872735168 := by
  decide +kernel
private theorem row12Cofactor3 : (∑ i∈Finset.range 32,row12CofactorSlice (96+i))=292066461930944 := by
  decide +kernel
private theorem row12Cofactor4 : (∑ i∈Finset.range 32,row12CofactorSlice (128+i))=289307845697984 := by
  decide +kernel
private theorem row12Cofactor5 : (∑ i∈Finset.range 32,row12CofactorSlice (160+i))=286545024036288 := by
  decide +kernel
private theorem row12Cofactor6 : (∑ i∈Finset.range 32,row12CofactorSlice (192+i))=283777996945856 := by
  decide +kernel
private theorem row12Cofactor7 : (∑ i∈Finset.range 32,row12CofactorSlice (224+i))=281006764426688 := by
  decide +kernel
private theorem row12Cofactor8 : (∑ i∈Finset.range 32,row12CofactorSlice (256+i))=278231326478784 := by
  decide +kernel
private theorem row12Cofactor9 : (∑ i∈Finset.range 32,row12CofactorSlice (288+i))=275451683102144 := by
  decide +kernel
private theorem row12Cofactor10 : (∑ i∈Finset.range 32,row12CofactorSlice (320+i))=272667834296768 := by
  decide +kernel
private theorem row12Cofactor11 : (∑ i∈Finset.range 32,row12CofactorSlice (352+i))=269879780062656 := by
  decide +kernel
private theorem row12Cofactor12 : (∑ i∈Finset.range 32,row12CofactorSlice (384+i))=267087520399808 := by
  decide +kernel
private theorem row12Cofactor13 : (∑ i∈Finset.range 32,row12CofactorSlice (416+i))=264291055308224 := by
  decide +kernel
private theorem row12Cofactor14 : (∑ i∈Finset.range 32,row12CofactorSlice (448+i))=261490384787904 := by
  decide +kernel
private theorem row12Cofactor15 : (∑ i∈Finset.range 32,row12CofactorSlice (480+i))=258685508838848 := by
  decide +kernel
private theorem row12Cofactor16 : (∑ i∈Finset.range 32,row12CofactorSlice (512+i))=255876427461056 := by
  decide +kernel
private theorem row12Cofactor17 : (∑ i∈Finset.range 32,row12CofactorSlice (544+i))=253063140654528 := by
  decide +kernel
private theorem row12Cofactor18 : (∑ i∈Finset.range 32,row12CofactorSlice (576+i))=250245648419264 := by
  decide +kernel
private theorem row12Cofactor19 : (∑ i∈Finset.range 32,row12CofactorSlice (608+i))=247423950755264 := by
  decide +kernel
private theorem row12Cofactor20 : (∑ i∈Finset.range 32,row12CofactorSlice (640+i))=244598047662528 := by
  decide +kernel
private theorem row12Cofactor21 : (∑ i∈Finset.range 32,row12CofactorSlice (672+i))=241767939141056 := by
  decide +kernel
private theorem row12Cofactor22 : (∑ i∈Finset.range 32,row12CofactorSlice (704+i))=238933625190848 := by
  decide +kernel
private theorem row12Cofactor23 : (∑ i∈Finset.range 32,row12CofactorSlice (736+i))=236095105811904 := by
  decide +kernel
private theorem row12Cofactor24 : (∑ i∈Finset.range 32,row12CofactorSlice (768+i))=233253653885614 := by
  decide +kernel
private theorem row12Cofactor25 : (∑ i∈Finset.range 22,row12CofactorSlice (800+i))=155126204006256 := by
  decide +kernel

private theorem row12Cofactor_count : fastShearCount 1048575 6368585243 821 5106 256679=6829581958204446 := by
  have p0 : (∑ i∈Finset.range 32,row12CofactorSlice i)=300317078057408 := by simpa only [Nat.zero_add] using row12Cofactor0
  have p1 : (∑ i∈Finset.range 64,row12CofactorSlice i)=597888156168064 := join row12CofactorSlice 32 32 300317078057408 297571078110656 p0 row12Cofactor1
  have p2 : (∑ i∈Finset.range 96,row12CofactorSlice i)=892709028903232 := join row12CofactorSlice 64 32 597888156168064 294820872735168 p1 row12Cofactor2
  have p3 : (∑ i∈Finset.range 128,row12CofactorSlice i)=1184775490834176 := join row12CofactorSlice 96 32 892709028903232 292066461930944 p2 row12Cofactor3
  have p4 : (∑ i∈Finset.range 160,row12CofactorSlice i)=1474083336532160 := join row12CofactorSlice 128 32 1184775490834176 289307845697984 p3 row12Cofactor4
  have p5 : (∑ i∈Finset.range 192,row12CofactorSlice i)=1760628360568448 := join row12CofactorSlice 160 32 1474083336532160 286545024036288 p4 row12Cofactor5
  have p6 : (∑ i∈Finset.range 224,row12CofactorSlice i)=2044406357514304 := join row12CofactorSlice 192 32 1760628360568448 283777996945856 p5 row12Cofactor6
  have p7 : (∑ i∈Finset.range 256,row12CofactorSlice i)=2325413121940992 := join row12CofactorSlice 224 32 2044406357514304 281006764426688 p6 row12Cofactor7
  have p8 : (∑ i∈Finset.range 288,row12CofactorSlice i)=2603644448419776 := join row12CofactorSlice 256 32 2325413121940992 278231326478784 p7 row12Cofactor8
  have p9 : (∑ i∈Finset.range 320,row12CofactorSlice i)=2879096131521920 := join row12CofactorSlice 288 32 2603644448419776 275451683102144 p8 row12Cofactor9
  have p10 : (∑ i∈Finset.range 352,row12CofactorSlice i)=3151763965818688 := join row12CofactorSlice 320 32 2879096131521920 272667834296768 p9 row12Cofactor10
  have p11 : (∑ i∈Finset.range 384,row12CofactorSlice i)=3421643745881344 := join row12CofactorSlice 352 32 3151763965818688 269879780062656 p10 row12Cofactor11
  have p12 : (∑ i∈Finset.range 416,row12CofactorSlice i)=3688731266281152 := join row12CofactorSlice 384 32 3421643745881344 267087520399808 p11 row12Cofactor12
  have p13 : (∑ i∈Finset.range 448,row12CofactorSlice i)=3953022321589376 := join row12CofactorSlice 416 32 3688731266281152 264291055308224 p12 row12Cofactor13
  have p14 : (∑ i∈Finset.range 480,row12CofactorSlice i)=4214512706377280 := join row12CofactorSlice 448 32 3953022321589376 261490384787904 p13 row12Cofactor14
  have p15 : (∑ i∈Finset.range 512,row12CofactorSlice i)=4473198215216128 := join row12CofactorSlice 480 32 4214512706377280 258685508838848 p14 row12Cofactor15
  have p16 : (∑ i∈Finset.range 544,row12CofactorSlice i)=4729074642677184 := join row12CofactorSlice 512 32 4473198215216128 255876427461056 p15 row12Cofactor16
  have p17 : (∑ i∈Finset.range 576,row12CofactorSlice i)=4982137783331712 := join row12CofactorSlice 544 32 4729074642677184 253063140654528 p16 row12Cofactor17
  have p18 : (∑ i∈Finset.range 608,row12CofactorSlice i)=5232383431750976 := join row12CofactorSlice 576 32 4982137783331712 250245648419264 p17 row12Cofactor18
  have p19 : (∑ i∈Finset.range 640,row12CofactorSlice i)=5479807382506240 := join row12CofactorSlice 608 32 5232383431750976 247423950755264 p18 row12Cofactor19
  have p20 : (∑ i∈Finset.range 672,row12CofactorSlice i)=5724405430168768 := join row12CofactorSlice 640 32 5479807382506240 244598047662528 p19 row12Cofactor20
  have p21 : (∑ i∈Finset.range 704,row12CofactorSlice i)=5966173369309824 := join row12CofactorSlice 672 32 5724405430168768 241767939141056 p20 row12Cofactor21
  have p22 : (∑ i∈Finset.range 736,row12CofactorSlice i)=6205106994500672 := join row12CofactorSlice 704 32 5966173369309824 238933625190848 p21 row12Cofactor22
  have p23 : (∑ i∈Finset.range 768,row12CofactorSlice i)=6441202100312576 := join row12CofactorSlice 736 32 6205106994500672 236095105811904 p22 row12Cofactor23
  have p24 : (∑ i∈Finset.range 800,row12CofactorSlice i)=6674455754198190 := join row12CofactorSlice 768 32 6441202100312576 233253653885614 p23 row12Cofactor24
  have p25 : (∑ i∈Finset.range 822,row12CofactorSlice i)=6829581958204446 := join row12CofactorSlice 800 22 6674455754198190 155126204006256 p24 row12Cofactor25
  exact p25

private def plan12 : ExteriorPlan := ⟨2000,822,264,10,265,5110⟩

private theorem row12_endpoint : plan12.numeric 1048575 5510000 1482269 2097152 234839 8592 256679 := by
  unfold ExteriorPlan.numeric
  dsimp only
  rw [show plan12.weight 1482269 2097152 234839 8592=6374095243 by decide,
    show 6374095243-5510000=6368585243 by decide,
    show plan12.s=822 by rfl, show plan12.J=5110 by rfl,
    show 822-1=821 by decide, show 5110-4=5106 by decide]
  rw [fastShearCount_eq _ _ _ _ _ (by decide),fastShearCount_eq _ _ _ _ _ (by decide),
    row12Source_count,row12Cofactor_count]
  simp only [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private def row13SourceSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityShear 1048575 6375259983 822 5110 258171 k r

private theorem row13Source0 : (∑ i∈Finset.range 32,row13SourceSlice (0+i))=300926631490912 := by
  decide +kernel
private theorem row13Source1 : (∑ i∈Finset.range 32,row13SourceSlice (32+i))=298178459619680 := by
  decide +kernel
private theorem row13Source2 : (∑ i∈Finset.range 32,row13SourceSlice (64+i))=295426057874784 := by
  decide +kernel
private theorem row13Source3 : (∑ i∈Finset.range 32,row13SourceSlice (96+i))=292669426256224 := by
  decide +kernel
private theorem row13Source4 : (∑ i∈Finset.range 32,row13SourceSlice (128+i))=289908564764000 := by
  decide +kernel
private theorem row13Source5 : (∑ i∈Finset.range 32,row13SourceSlice (160+i))=287143473398112 := by
  decide +kernel
private theorem row13Source6 : (∑ i∈Finset.range 32,row13SourceSlice (192+i))=284374152158560 := by
  decide +kernel
private theorem row13Source7 : (∑ i∈Finset.range 32,row13SourceSlice (224+i))=281600601045344 := by
  decide +kernel
private theorem row13Source8 : (∑ i∈Finset.range 32,row13SourceSlice (256+i))=278822820058464 := by
  decide +kernel
private theorem row13Source9 : (∑ i∈Finset.range 32,row13SourceSlice (288+i))=276040809197920 := by
  decide +kernel
private theorem row13Source10 : (∑ i∈Finset.range 32,row13SourceSlice (320+i))=273254568463712 := by
  decide +kernel
private theorem row13Source11 : (∑ i∈Finset.range 32,row13SourceSlice (352+i))=270464097855840 := by
  decide +kernel
private theorem row13Source12 : (∑ i∈Finset.range 32,row13SourceSlice (384+i))=267669397374304 := by
  decide +kernel
private theorem row13Source13 : (∑ i∈Finset.range 32,row13SourceSlice (416+i))=264870467019104 := by
  decide +kernel
private theorem row13Source14 : (∑ i∈Finset.range 32,row13SourceSlice (448+i))=262067306790240 := by
  decide +kernel
private theorem row13Source15 : (∑ i∈Finset.range 32,row13SourceSlice (480+i))=259259916687712 := by
  decide +kernel
private theorem row13Source16 : (∑ i∈Finset.range 32,row13SourceSlice (512+i))=256448296711520 := by
  decide +kernel
private theorem row13Source17 : (∑ i∈Finset.range 32,row13SourceSlice (544+i))=253632446861664 := by
  decide +kernel
private theorem row13Source18 : (∑ i∈Finset.range 32,row13SourceSlice (576+i))=250812367138144 := by
  decide +kernel
private theorem row13Source19 : (∑ i∈Finset.range 32,row13SourceSlice (608+i))=247988057540960 := by
  decide +kernel
private theorem row13Source20 : (∑ i∈Finset.range 32,row13SourceSlice (640+i))=245159518070112 := by
  decide +kernel
private theorem row13Source21 : (∑ i∈Finset.range 32,row13SourceSlice (672+i))=242326748725600 := by
  decide +kernel
private theorem row13Source22 : (∑ i∈Finset.range 32,row13SourceSlice (704+i))=239489749507424 := by
  decide +kernel
private theorem row13Source23 : (∑ i∈Finset.range 32,row13SourceSlice (736+i))=236648520415584 := by
  decide +kernel
private theorem row13Source24 : (∑ i∈Finset.range 32,row13SourceSlice (768+i))=233804173050625 := by
  decide +kernel
private theorem row13Source25 : (∑ i∈Finset.range 23,row13SourceSlice (800+i))=162695396503898 := by
  decide +kernel

private theorem row13Source_count : fastShearCount 1048575 6375259983 822 5110 258171=6851682024580443 := by
  have p0 : (∑ i∈Finset.range 32,row13SourceSlice i)=300926631490912 := by simpa only [Nat.zero_add] using row13Source0
  have p1 : (∑ i∈Finset.range 64,row13SourceSlice i)=599105091110592 := join row13SourceSlice 32 32 300926631490912 298178459619680 p0 row13Source1
  have p2 : (∑ i∈Finset.range 96,row13SourceSlice i)=894531148985376 := join row13SourceSlice 64 32 599105091110592 295426057874784 p1 row13Source2
  have p3 : (∑ i∈Finset.range 128,row13SourceSlice i)=1187200575241600 := join row13SourceSlice 96 32 894531148985376 292669426256224 p2 row13Source3
  have p4 : (∑ i∈Finset.range 160,row13SourceSlice i)=1477109140005600 := join row13SourceSlice 128 32 1187200575241600 289908564764000 p3 row13Source4
  have p5 : (∑ i∈Finset.range 192,row13SourceSlice i)=1764252613403712 := join row13SourceSlice 160 32 1477109140005600 287143473398112 p4 row13Source5
  have p6 : (∑ i∈Finset.range 224,row13SourceSlice i)=2048626765562272 := join row13SourceSlice 192 32 1764252613403712 284374152158560 p5 row13Source6
  have p7 : (∑ i∈Finset.range 256,row13SourceSlice i)=2330227366607616 := join row13SourceSlice 224 32 2048626765562272 281600601045344 p6 row13Source7
  have p8 : (∑ i∈Finset.range 288,row13SourceSlice i)=2609050186666080 := join row13SourceSlice 256 32 2330227366607616 278822820058464 p7 row13Source8
  have p9 : (∑ i∈Finset.range 320,row13SourceSlice i)=2885090995864000 := join row13SourceSlice 288 32 2609050186666080 276040809197920 p8 row13Source9
  have p10 : (∑ i∈Finset.range 352,row13SourceSlice i)=3158345564327712 := join row13SourceSlice 320 32 2885090995864000 273254568463712 p9 row13Source10
  have p11 : (∑ i∈Finset.range 384,row13SourceSlice i)=3428809662183552 := join row13SourceSlice 352 32 3158345564327712 270464097855840 p10 row13Source11
  have p12 : (∑ i∈Finset.range 416,row13SourceSlice i)=3696479059557856 := join row13SourceSlice 384 32 3428809662183552 267669397374304 p11 row13Source12
  have p13 : (∑ i∈Finset.range 448,row13SourceSlice i)=3961349526576960 := join row13SourceSlice 416 32 3696479059557856 264870467019104 p12 row13Source13
  have p14 : (∑ i∈Finset.range 480,row13SourceSlice i)=4223416833367200 := join row13SourceSlice 448 32 3961349526576960 262067306790240 p13 row13Source14
  have p15 : (∑ i∈Finset.range 512,row13SourceSlice i)=4482676750054912 := join row13SourceSlice 480 32 4223416833367200 259259916687712 p14 row13Source15
  have p16 : (∑ i∈Finset.range 544,row13SourceSlice i)=4739125046766432 := join row13SourceSlice 512 32 4482676750054912 256448296711520 p15 row13Source16
  have p17 : (∑ i∈Finset.range 576,row13SourceSlice i)=4992757493628096 := join row13SourceSlice 544 32 4739125046766432 253632446861664 p16 row13Source17
  have p18 : (∑ i∈Finset.range 608,row13SourceSlice i)=5243569860766240 := join row13SourceSlice 576 32 4992757493628096 250812367138144 p17 row13Source18
  have p19 : (∑ i∈Finset.range 640,row13SourceSlice i)=5491557918307200 := join row13SourceSlice 608 32 5243569860766240 247988057540960 p18 row13Source19
  have p20 : (∑ i∈Finset.range 672,row13SourceSlice i)=5736717436377312 := join row13SourceSlice 640 32 5491557918307200 245159518070112 p19 row13Source20
  have p21 : (∑ i∈Finset.range 704,row13SourceSlice i)=5979044185102912 := join row13SourceSlice 672 32 5736717436377312 242326748725600 p20 row13Source21
  have p22 : (∑ i∈Finset.range 736,row13SourceSlice i)=6218533934610336 := join row13SourceSlice 704 32 5979044185102912 239489749507424 p21 row13Source22
  have p23 : (∑ i∈Finset.range 768,row13SourceSlice i)=6455182455025920 := join row13SourceSlice 736 32 6218533934610336 236648520415584 p22 row13Source23
  have p24 : (∑ i∈Finset.range 800,row13SourceSlice i)=6688986628076545 := join row13SourceSlice 768 32 6455182455025920 233804173050625 p23 row13Source24
  have p25 : (∑ i∈Finset.range 823,row13SourceSlice i)=6851682024580443 := join row13SourceSlice 800 23 6688986628076545 162695396503898 p24 row13Source25
  exact p25

private def row13CofactorSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityShear 1048575 6369749983 821 5106 258171 k r

private theorem row13Cofactor0 : (∑ i∈Finset.range 32,row13CofactorSlice (0+i))=300412247222112 := by
  decide +kernel
private theorem row13Cofactor1 : (∑ i∈Finset.range 32,row13CofactorSlice (32+i))=297666222830432 := by
  decide +kernel
private theorem row13Cofactor2 : (∑ i∈Finset.range 32,row13CofactorSlice (64+i))=294915968565088 := by
  decide +kernel
private theorem row13Cofactor3 : (∑ i∈Finset.range 32,row13CofactorSlice (96+i))=292161484426080 := by
  decide +kernel
private theorem row13Cofactor4 : (∑ i∈Finset.range 32,row13CofactorSlice (128+i))=289402770413408 := by
  decide +kernel
private theorem row13Cofactor5 : (∑ i∈Finset.range 32,row13CofactorSlice (160+i))=286639826527072 := by
  decide +kernel
private theorem row13Cofactor6 : (∑ i∈Finset.range 32,row13CofactorSlice (192+i))=283872652767072 := by
  decide +kernel
private theorem row13Cofactor7 : (∑ i∈Finset.range 32,row13CofactorSlice (224+i))=281101249133408 := by
  decide +kernel
private theorem row13Cofactor8 : (∑ i∈Finset.range 32,row13CofactorSlice (256+i))=278325615626080 := by
  decide +kernel
private theorem row13Cofactor9 : (∑ i∈Finset.range 32,row13CofactorSlice (288+i))=275545752245088 := by
  decide +kernel
private theorem row13Cofactor10 : (∑ i∈Finset.range 32,row13CofactorSlice (320+i))=272761658990432 := by
  decide +kernel
private theorem row13Cofactor11 : (∑ i∈Finset.range 32,row13CofactorSlice (352+i))=269973335862112 := by
  decide +kernel
private theorem row13Cofactor12 : (∑ i∈Finset.range 32,row13CofactorSlice (384+i))=267180782860128 := by
  decide +kernel
private theorem row13Cofactor13 : (∑ i∈Finset.range 32,row13CofactorSlice (416+i))=264383999984480 := by
  decide +kernel
private theorem row13Cofactor14 : (∑ i∈Finset.range 32,row13CofactorSlice (448+i))=261582987235168 := by
  decide +kernel
private theorem row13Cofactor15 : (∑ i∈Finset.range 32,row13CofactorSlice (480+i))=258777744612192 := by
  decide +kernel
private theorem row13Cofactor16 : (∑ i∈Finset.range 32,row13CofactorSlice (512+i))=255968272115552 := by
  decide +kernel
private theorem row13Cofactor17 : (∑ i∈Finset.range 32,row13CofactorSlice (544+i))=253154569745248 := by
  decide +kernel
private theorem row13Cofactor18 : (∑ i∈Finset.range 32,row13CofactorSlice (576+i))=250336637501280 := by
  decide +kernel
private theorem row13Cofactor19 : (∑ i∈Finset.range 32,row13CofactorSlice (608+i))=247514475383648 := by
  decide +kernel
private theorem row13Cofactor20 : (∑ i∈Finset.range 32,row13CofactorSlice (640+i))=244688083392352 := by
  decide +kernel
private theorem row13Cofactor21 : (∑ i∈Finset.range 32,row13CofactorSlice (672+i))=241857461527392 := by
  decide +kernel
private theorem row13Cofactor22 : (∑ i∈Finset.range 32,row13CofactorSlice (704+i))=239022609788768 := by
  decide +kernel
private theorem row13Cofactor23 : (∑ i∈Finset.range 32,row13CofactorSlice (736+i))=236183528176480 := by
  decide +kernel
private theorem row13Cofactor24 : (∑ i∈Finset.range 32,row13CofactorSlice (768+i))=233341490391638 := by
  decide +kernel
private theorem row13Cofactor25 : (∑ i∈Finset.range 22,row13CofactorSlice (800+i))=155184884439112 := by
  decide +kernel

private theorem row13Cofactor_count : fastShearCount 1048575 6369749983 821 5106 258171=6831956311761822 := by
  have p0 : (∑ i∈Finset.range 32,row13CofactorSlice i)=300412247222112 := by simpa only [Nat.zero_add] using row13Cofactor0
  have p1 : (∑ i∈Finset.range 64,row13CofactorSlice i)=598078470052544 := join row13CofactorSlice 32 32 300412247222112 297666222830432 p0 row13Cofactor1
  have p2 : (∑ i∈Finset.range 96,row13CofactorSlice i)=892994438617632 := join row13CofactorSlice 64 32 598078470052544 294915968565088 p1 row13Cofactor2
  have p3 : (∑ i∈Finset.range 128,row13CofactorSlice i)=1185155923043712 := join row13CofactorSlice 96 32 892994438617632 292161484426080 p2 row13Cofactor3
  have p4 : (∑ i∈Finset.range 160,row13CofactorSlice i)=1474558693457120 := join row13CofactorSlice 128 32 1185155923043712 289402770413408 p3 row13Cofactor4
  have p5 : (∑ i∈Finset.range 192,row13CofactorSlice i)=1761198519984192 := join row13CofactorSlice 160 32 1474558693457120 286639826527072 p4 row13Cofactor5
  have p6 : (∑ i∈Finset.range 224,row13CofactorSlice i)=2045071172751264 := join row13CofactorSlice 192 32 1761198519984192 283872652767072 p5 row13Cofactor6
  have p7 : (∑ i∈Finset.range 256,row13CofactorSlice i)=2326172421884672 := join row13CofactorSlice 224 32 2045071172751264 281101249133408 p6 row13Cofactor7
  have p8 : (∑ i∈Finset.range 288,row13CofactorSlice i)=2604498037510752 := join row13CofactorSlice 256 32 2326172421884672 278325615626080 p7 row13Cofactor8
  have p9 : (∑ i∈Finset.range 320,row13CofactorSlice i)=2880043789755840 := join row13CofactorSlice 288 32 2604498037510752 275545752245088 p8 row13Cofactor9
  have p10 : (∑ i∈Finset.range 352,row13CofactorSlice i)=3152805448746272 := join row13CofactorSlice 320 32 2880043789755840 272761658990432 p9 row13Cofactor10
  have p11 : (∑ i∈Finset.range 384,row13CofactorSlice i)=3422778784608384 := join row13CofactorSlice 352 32 3152805448746272 269973335862112 p10 row13Cofactor11
  have p12 : (∑ i∈Finset.range 416,row13CofactorSlice i)=3689959567468512 := join row13CofactorSlice 384 32 3422778784608384 267180782860128 p11 row13Cofactor12
  have p13 : (∑ i∈Finset.range 448,row13CofactorSlice i)=3954343567452992 := join row13CofactorSlice 416 32 3689959567468512 264383999984480 p12 row13Cofactor13
  have p14 : (∑ i∈Finset.range 480,row13CofactorSlice i)=4215926554688160 := join row13CofactorSlice 448 32 3954343567452992 261582987235168 p13 row13Cofactor14
  have p15 : (∑ i∈Finset.range 512,row13CofactorSlice i)=4474704299300352 := join row13CofactorSlice 480 32 4215926554688160 258777744612192 p14 row13Cofactor15
  have p16 : (∑ i∈Finset.range 544,row13CofactorSlice i)=4730672571415904 := join row13CofactorSlice 512 32 4474704299300352 255968272115552 p15 row13Cofactor16
  have p17 : (∑ i∈Finset.range 576,row13CofactorSlice i)=4983827141161152 := join row13CofactorSlice 544 32 4730672571415904 253154569745248 p16 row13Cofactor17
  have p18 : (∑ i∈Finset.range 608,row13CofactorSlice i)=5234163778662432 := join row13CofactorSlice 576 32 4983827141161152 250336637501280 p17 row13Cofactor18
  have p19 : (∑ i∈Finset.range 640,row13CofactorSlice i)=5481678254046080 := join row13CofactorSlice 608 32 5234163778662432 247514475383648 p18 row13Cofactor19
  have p20 : (∑ i∈Finset.range 672,row13CofactorSlice i)=5726366337438432 := join row13CofactorSlice 640 32 5481678254046080 244688083392352 p19 row13Cofactor20
  have p21 : (∑ i∈Finset.range 704,row13CofactorSlice i)=5968223798965824 := join row13CofactorSlice 672 32 5726366337438432 241857461527392 p20 row13Cofactor21
  have p22 : (∑ i∈Finset.range 736,row13CofactorSlice i)=6207246408754592 := join row13CofactorSlice 704 32 5968223798965824 239022609788768 p21 row13Cofactor22
  have p23 : (∑ i∈Finset.range 768,row13CofactorSlice i)=6443429936931072 := join row13CofactorSlice 736 32 6207246408754592 236183528176480 p22 row13Cofactor23
  have p24 : (∑ i∈Finset.range 800,row13CofactorSlice i)=6676771427322710 := join row13CofactorSlice 768 32 6443429936931072 233341490391638 p23 row13Cofactor24
  have p25 : (∑ i∈Finset.range 822,row13CofactorSlice i)=6831956311761822 := join row13CofactorSlice 800 22 6676771427322710 155184884439112 p24 row13Cofactor25
  exact p25

private def plan13 : ExteriorPlan := ⟨2000,822,264,10,265,5110⟩

private theorem row13_endpoint : plan13.numeric 1048575 5510000 1482269 2097152 237078 8635 258171 := by
  unfold ExteriorPlan.numeric
  dsimp only
  rw [show plan13.weight 1482269 2097152 237078 8635=6375259983 by decide,
    show 6375259983-5510000=6369749983 by decide,
    show plan13.s=822 by rfl, show plan13.J=5110 by rfl,
    show 822-1=821 by decide, show 5110-4=5106 by decide]
  rw [fastShearCount_eq _ _ _ _ _ (by decide),fastShearCount_eq _ _ _ _ _ (by decide),
    row13Source_count,row13Cofactor_count]
  simp only [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private def row14SourceSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityShear 1048575 6376424193 822 5110 259664 k r

private theorem row14Source0 : (∑ i∈Finset.range 32,row14SourceSlice (0+i))=301021831854960 := by
  decide +kernel
private theorem row14Source1 : (∑ i∈Finset.range 32,row14SourceSlice (32+i))=298273635522416 := by
  decide +kernel
private theorem row14Source2 : (∑ i∈Finset.range 32,row14SourceSlice (64+i))=295521184854896 := by
  decide +kernel
private theorem row14Source3 : (∑ i∈Finset.range 32,row14SourceSlice (96+i))=292764479852400 := by
  decide +kernel
private theorem row14Source4 : (∑ i∈Finset.range 32,row14SourceSlice (128+i))=290003520514928 := by
  decide +kernel
private theorem row14Source5 : (∑ i∈Finset.range 32,row14SourceSlice (160+i))=287238306842480 := by
  decide +kernel
private theorem row14Source6 : (∑ i∈Finset.range 32,row14SourceSlice (192+i))=284468838835056 := by
  decide +kernel
private theorem row14Source7 : (∑ i∈Finset.range 32,row14SourceSlice (224+i))=281695116492656 := by
  decide +kernel
private theorem row14Source8 : (∑ i∈Finset.range 32,row14SourceSlice (256+i))=278917139815280 := by
  decide +kernel
private theorem row14Source9 : (∑ i∈Finset.range 32,row14SourceSlice (288+i))=276134908802928 := by
  decide +kernel
private theorem row14Source10 : (∑ i∈Finset.range 32,row14SourceSlice (320+i))=273348423455600 := by
  decide +kernel
private theorem row14Source11 : (∑ i∈Finset.range 32,row14SourceSlice (352+i))=270557683773296 := by
  decide +kernel
private theorem row14Source12 : (∑ i∈Finset.range 32,row14SourceSlice (384+i))=267762689756016 := by
  decide +kernel
private theorem row14Source13 : (∑ i∈Finset.range 32,row14SourceSlice (416+i))=264963441403760 := by
  decide +kernel
private theorem row14Source14 : (∑ i∈Finset.range 32,row14SourceSlice (448+i))=262159938716528 := by
  decide +kernel
private theorem row14Source15 : (∑ i∈Finset.range 32,row14SourceSlice (480+i))=259352181694320 := by
  decide +kernel
private theorem row14Source16 : (∑ i∈Finset.range 32,row14SourceSlice (512+i))=256540170337136 := by
  decide +kernel
private theorem row14Source17 : (∑ i∈Finset.range 32,row14SourceSlice (544+i))=253723904644976 := by
  decide +kernel
private theorem row14Source18 : (∑ i∈Finset.range 32,row14SourceSlice (576+i))=250903384617840 := by
  decide +kernel
private theorem row14Source19 : (∑ i∈Finset.range 32,row14SourceSlice (608+i))=248078610255728 := by
  decide +kernel
private theorem row14Source20 : (∑ i∈Finset.range 32,row14SourceSlice (640+i))=245249581558640 := by
  decide +kernel
private theorem row14Source21 : (∑ i∈Finset.range 32,row14SourceSlice (672+i))=242416298526576 := by
  decide +kernel
private theorem row14Source22 : (∑ i∈Finset.range 32,row14SourceSlice (704+i))=239578761159536 := by
  decide +kernel
private theorem row14Source23 : (∑ i∈Finset.range 32,row14SourceSlice (736+i))=236736969457520 := by
  decide +kernel
private theorem row14Source24 : (∑ i∈Finset.range 32,row14SourceSlice (768+i))=233892036036362 := by
  decide +kernel
private theorem row14Source25 : (∑ i∈Finset.range 23,row14SourceSlice (800+i))=162756818473675 := by
  decide +kernel

private theorem row14Source_count : fastShearCount 1048575 6376424193 822 5110 259664=6854059857255509 := by
  have p0 : (∑ i∈Finset.range 32,row14SourceSlice i)=301021831854960 := by simpa only [Nat.zero_add] using row14Source0
  have p1 : (∑ i∈Finset.range 64,row14SourceSlice i)=599295467377376 := join row14SourceSlice 32 32 301021831854960 298273635522416 p0 row14Source1
  have p2 : (∑ i∈Finset.range 96,row14SourceSlice i)=894816652232272 := join row14SourceSlice 64 32 599295467377376 295521184854896 p1 row14Source2
  have p3 : (∑ i∈Finset.range 128,row14SourceSlice i)=1187581132084672 := join row14SourceSlice 96 32 894816652232272 292764479852400 p2 row14Source3
  have p4 : (∑ i∈Finset.range 160,row14SourceSlice i)=1477584652599600 := join row14SourceSlice 128 32 1187581132084672 290003520514928 p3 row14Source4
  have p5 : (∑ i∈Finset.range 192,row14SourceSlice i)=1764822959442080 := join row14SourceSlice 160 32 1477584652599600 287238306842480 p4 row14Source5
  have p6 : (∑ i∈Finset.range 224,row14SourceSlice i)=2049291798277136 := join row14SourceSlice 192 32 1764822959442080 284468838835056 p5 row14Source6
  have p7 : (∑ i∈Finset.range 256,row14SourceSlice i)=2330986914769792 := join row14SourceSlice 224 32 2049291798277136 281695116492656 p6 row14Source7
  have p8 : (∑ i∈Finset.range 288,row14SourceSlice i)=2609904054585072 := join row14SourceSlice 256 32 2330986914769792 278917139815280 p7 row14Source8
  have p9 : (∑ i∈Finset.range 320,row14SourceSlice i)=2886038963388000 := join row14SourceSlice 288 32 2609904054585072 276134908802928 p8 row14Source9
  have p10 : (∑ i∈Finset.range 352,row14SourceSlice i)=3159387386843600 := join row14SourceSlice 320 32 2886038963388000 273348423455600 p9 row14Source10
  have p11 : (∑ i∈Finset.range 384,row14SourceSlice i)=3429945070616896 := join row14SourceSlice 352 32 3159387386843600 270557683773296 p10 row14Source11
  have p12 : (∑ i∈Finset.range 416,row14SourceSlice i)=3697707760372912 := join row14SourceSlice 384 32 3429945070616896 267762689756016 p11 row14Source12
  have p13 : (∑ i∈Finset.range 448,row14SourceSlice i)=3962671201776672 := join row14SourceSlice 416 32 3697707760372912 264963441403760 p12 row14Source13
  have p14 : (∑ i∈Finset.range 480,row14SourceSlice i)=4224831140493200 := join row14SourceSlice 448 32 3962671201776672 262159938716528 p13 row14Source14
  have p15 : (∑ i∈Finset.range 512,row14SourceSlice i)=4484183322187520 := join row14SourceSlice 480 32 4224831140493200 259352181694320 p14 row14Source15
  have p16 : (∑ i∈Finset.range 544,row14SourceSlice i)=4740723492524656 := join row14SourceSlice 512 32 4484183322187520 256540170337136 p15 row14Source16
  have p17 : (∑ i∈Finset.range 576,row14SourceSlice i)=4994447397169632 := join row14SourceSlice 544 32 4740723492524656 253723904644976 p16 row14Source17
  have p18 : (∑ i∈Finset.range 608,row14SourceSlice i)=5245350781787472 := join row14SourceSlice 576 32 4994447397169632 250903384617840 p17 row14Source18
  have p19 : (∑ i∈Finset.range 640,row14SourceSlice i)=5493429392043200 := join row14SourceSlice 608 32 5245350781787472 248078610255728 p18 row14Source19
  have p20 : (∑ i∈Finset.range 672,row14SourceSlice i)=5738678973601840 := join row14SourceSlice 640 32 5493429392043200 245249581558640 p19 row14Source20
  have p21 : (∑ i∈Finset.range 704,row14SourceSlice i)=5981095272128416 := join row14SourceSlice 672 32 5738678973601840 242416298526576 p20 row14Source21
  have p22 : (∑ i∈Finset.range 736,row14SourceSlice i)=6220674033287952 := join row14SourceSlice 704 32 5981095272128416 239578761159536 p21 row14Source22
  have p23 : (∑ i∈Finset.range 768,row14SourceSlice i)=6457411002745472 := join row14SourceSlice 736 32 6220674033287952 236736969457520 p22 row14Source23
  have p24 : (∑ i∈Finset.range 800,row14SourceSlice i)=6691303038781834 := join row14SourceSlice 768 32 6457411002745472 233892036036362 p23 row14Source24
  have p25 : (∑ i∈Finset.range 823,row14SourceSlice i)=6854059857255509 := join row14SourceSlice 800 23 6691303038781834 162756818473675 p24 row14Source25
  exact p25

private def row14CofactorSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityShear 1048575 6370914193 821 5106 259664 k r

private theorem row14Cofactor0 : (∑ i∈Finset.range 32,row14CofactorSlice (0+i))=300507373076720 := by
  decide +kernel
private theorem row14Cofactor1 : (∑ i∈Finset.range 32,row14CofactorSlice (32+i))=297761324223728 := by
  decide +kernel
private theorem row14Cofactor2 : (∑ i∈Finset.range 32,row14CofactorSlice (64+i))=295011021035760 := by
  decide +kernel
private theorem row14Cofactor3 : (∑ i∈Finset.range 32,row14CofactorSlice (96+i))=292256463512816 := by
  decide +kernel
private theorem row14Cofactor4 : (∑ i∈Finset.range 32,row14CofactorSlice (128+i))=289497651654896 := by
  decide +kernel
private theorem row14Cofactor5 : (∑ i∈Finset.range 32,row14CofactorSlice (160+i))=286734585462000 := by
  decide +kernel
private theorem row14Cofactor6 : (∑ i∈Finset.range 32,row14CofactorSlice (192+i))=283967264934128 := by
  decide +kernel
private theorem row14Cofactor7 : (∑ i∈Finset.range 32,row14CofactorSlice (224+i))=281195690071280 := by
  decide +kernel
private theorem row14Cofactor8 : (∑ i∈Finset.range 32,row14CofactorSlice (256+i))=278419860873456 := by
  decide +kernel
private theorem row14Cofactor9 : (∑ i∈Finset.range 32,row14CofactorSlice (288+i))=275639777340656 := by
  decide +kernel
private theorem row14Cofactor10 : (∑ i∈Finset.range 32,row14CofactorSlice (320+i))=272855439472880 := by
  decide +kernel
private theorem row14Cofactor11 : (∑ i∈Finset.range 32,row14CofactorSlice (352+i))=270066847270128 := by
  decide +kernel
private theorem row14Cofactor12 : (∑ i∈Finset.range 32,row14CofactorSlice (384+i))=267274000732400 := by
  decide +kernel
private theorem row14Cofactor13 : (∑ i∈Finset.range 32,row14CofactorSlice (416+i))=264476899859696 := by
  decide +kernel
private theorem row14Cofactor14 : (∑ i∈Finset.range 32,row14CofactorSlice (448+i))=261675544652016 := by
  decide +kernel
private theorem row14Cofactor15 : (∑ i∈Finset.range 32,row14CofactorSlice (480+i))=258869935109360 := by
  decide +kernel
private theorem row14Cofactor16 : (∑ i∈Finset.range 32,row14CofactorSlice (512+i))=256060071231728 := by
  decide +kernel
private theorem row14Cofactor17 : (∑ i∈Finset.range 32,row14CofactorSlice (544+i))=253245953019120 := by
  decide +kernel
private theorem row14Cofactor18 : (∑ i∈Finset.range 32,row14CofactorSlice (576+i))=250427580471536 := by
  decide +kernel
private theorem row14Cofactor19 : (∑ i∈Finset.range 32,row14CofactorSlice (608+i))=247604953588976 := by
  decide +kernel
private theorem row14Cofactor20 : (∑ i∈Finset.range 32,row14CofactorSlice (640+i))=244778072371440 := by
  decide +kernel
private theorem row14Cofactor21 : (∑ i∈Finset.range 32,row14CofactorSlice (672+i))=241946936818928 := by
  decide +kernel
private theorem row14Cofactor22 : (∑ i∈Finset.range 32,row14CofactorSlice (704+i))=239111546931440 := by
  decide +kernel
private theorem row14Cofactor23 : (∑ i∈Finset.range 32,row14CofactorSlice (736+i))=236271902708976 := by
  decide +kernel
private theorem row14Cofactor24 : (∑ i∈Finset.range 32,row14CofactorSlice (768+i))=233429278838719 := by
  decide +kernel
private theorem row14Cofactor25 : (∑ i∈Finset.range 22,row14CofactorSlice (800+i))=155243532714861 := by
  decide +kernel

private theorem row14Cofactor_count : fastShearCount 1048575 6370914193 821 5106 259664=6834329507977644 := by
  have p0 : (∑ i∈Finset.range 32,row14CofactorSlice i)=300507373076720 := by simpa only [Nat.zero_add] using row14Cofactor0
  have p1 : (∑ i∈Finset.range 64,row14CofactorSlice i)=598268697300448 := join row14CofactorSlice 32 32 300507373076720 297761324223728 p0 row14Cofactor1
  have p2 : (∑ i∈Finset.range 96,row14CofactorSlice i)=893279718336208 := join row14CofactorSlice 64 32 598268697300448 295011021035760 p1 row14Cofactor2
  have p3 : (∑ i∈Finset.range 128,row14CofactorSlice i)=1185536181849024 := join row14CofactorSlice 96 32 893279718336208 292256463512816 p2 row14Cofactor3
  have p4 : (∑ i∈Finset.range 160,row14CofactorSlice i)=1475033833503920 := join row14CofactorSlice 128 32 1185536181849024 289497651654896 p3 row14Cofactor4
  have p5 : (∑ i∈Finset.range 192,row14CofactorSlice i)=1761768418965920 := join row14CofactorSlice 160 32 1475033833503920 286734585462000 p4 row14Cofactor5
  have p6 : (∑ i∈Finset.range 224,row14CofactorSlice i)=2045735683900048 := join row14CofactorSlice 192 32 1761768418965920 283967264934128 p5 row14Cofactor6
  have p7 : (∑ i∈Finset.range 256,row14CofactorSlice i)=2326931373971328 := join row14CofactorSlice 224 32 2045735683900048 281195690071280 p6 row14Cofactor7
  have p8 : (∑ i∈Finset.range 288,row14CofactorSlice i)=2605351234844784 := join row14CofactorSlice 256 32 2326931373971328 278419860873456 p7 row14Cofactor8
  have p9 : (∑ i∈Finset.range 320,row14CofactorSlice i)=2880991012185440 := join row14CofactorSlice 288 32 2605351234844784 275639777340656 p8 row14Cofactor9
  have p10 : (∑ i∈Finset.range 352,row14CofactorSlice i)=3153846451658320 := join row14CofactorSlice 320 32 2880991012185440 272855439472880 p9 row14Cofactor10
  have p11 : (∑ i∈Finset.range 384,row14CofactorSlice i)=3423913298928448 := join row14CofactorSlice 352 32 3153846451658320 270066847270128 p10 row14Cofactor11
  have p12 : (∑ i∈Finset.range 416,row14CofactorSlice i)=3691187299660848 := join row14CofactorSlice 384 32 3423913298928448 267274000732400 p11 row14Cofactor12
  have p13 : (∑ i∈Finset.range 448,row14CofactorSlice i)=3955664199520544 := join row14CofactorSlice 416 32 3691187299660848 264476899859696 p12 row14Cofactor13
  have p14 : (∑ i∈Finset.range 480,row14CofactorSlice i)=4217339744172560 := join row14CofactorSlice 448 32 3955664199520544 261675544652016 p13 row14Cofactor14
  have p15 : (∑ i∈Finset.range 512,row14CofactorSlice i)=4476209679281920 := join row14CofactorSlice 480 32 4217339744172560 258869935109360 p14 row14Cofactor15
  have p16 : (∑ i∈Finset.range 544,row14CofactorSlice i)=4732269750513648 := join row14CofactorSlice 512 32 4476209679281920 256060071231728 p15 row14Cofactor16
  have p17 : (∑ i∈Finset.range 576,row14CofactorSlice i)=4985515703532768 := join row14CofactorSlice 544 32 4732269750513648 253245953019120 p16 row14Cofactor17
  have p18 : (∑ i∈Finset.range 608,row14CofactorSlice i)=5235943284004304 := join row14CofactorSlice 576 32 4985515703532768 250427580471536 p17 row14Cofactor18
  have p19 : (∑ i∈Finset.range 640,row14CofactorSlice i)=5483548237593280 := join row14CofactorSlice 608 32 5235943284004304 247604953588976 p18 row14Cofactor19
  have p20 : (∑ i∈Finset.range 672,row14CofactorSlice i)=5728326309964720 := join row14CofactorSlice 640 32 5483548237593280 244778072371440 p19 row14Cofactor20
  have p21 : (∑ i∈Finset.range 704,row14CofactorSlice i)=5970273246783648 := join row14CofactorSlice 672 32 5728326309964720 241946936818928 p20 row14Cofactor21
  have p22 : (∑ i∈Finset.range 736,row14CofactorSlice i)=6209384793715088 := join row14CofactorSlice 704 32 5970273246783648 239111546931440 p21 row14Cofactor22
  have p23 : (∑ i∈Finset.range 768,row14CofactorSlice i)=6445656696424064 := join row14CofactorSlice 736 32 6209384793715088 236271902708976 p22 row14Cofactor23
  have p24 : (∑ i∈Finset.range 800,row14CofactorSlice i)=6679085975262783 := join row14CofactorSlice 768 32 6445656696424064 233429278838719 p23 row14Cofactor24
  have p25 : (∑ i∈Finset.range 822,row14CofactorSlice i)=6834329507977644 := join row14CofactorSlice 800 22 6679085975262783 155243532714861 p24 row14Cofactor25
  exact p25

private def plan14 : ExteriorPlan := ⟨2000,822,264,10,265,5110⟩

private theorem row14_endpoint : plan14.numeric 1048575 5510000 1482269 2097152 239316 8678 259664 := by
  unfold ExteriorPlan.numeric
  dsimp only
  rw [show plan14.weight 1482269 2097152 239316 8678=6376424193 by decide,
    show 6376424193-5510000=6370914193 by decide,
    show plan14.s=822 by rfl, show plan14.J=5110 by rfl,
    show 822-1=821 by decide, show 5110-4=5106 by decide]
  rw [fastShearCount_eq _ _ _ _ _ (by decide),fastShearCount_eq _ _ _ _ _ (by decide),
    row14Source_count,row14Cofactor_count]
  simp only [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private def row15SourceSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityShear 1048575 6377589463 822 5110 261156 k r

private theorem row15Source0 : (∑ i∈Finset.range 32,row15SourceSlice (0+i))=301117118904304 := by
  decide +kernel
private theorem row15Source1 : (∑ i∈Finset.range 32,row15SourceSlice (32+i))=298368898126832 := by
  decide +kernel
private theorem row15Source2 : (∑ i∈Finset.range 32,row15SourceSlice (64+i))=295616398569456 := by
  decide +kernel
private theorem row15Source3 : (∑ i∈Finset.range 32,row15SourceSlice (96+i))=292859620232176 := by
  decide +kernel
private theorem row15Source4 : (∑ i∈Finset.range 32,row15SourceSlice (128+i))=290098563114992 := by
  decide +kernel
private theorem row15Source5 : (∑ i∈Finset.range 32,row15SourceSlice (160+i))=287333227217904 := by
  decide +kernel
private theorem row15Source6 : (∑ i∈Finset.range 32,row15SourceSlice (192+i))=284563612540912 := by
  decide +kernel
private theorem row15Source7 : (∑ i∈Finset.range 32,row15SourceSlice (224+i))=281789719084016 := by
  decide +kernel
private theorem row15Source8 : (∑ i∈Finset.range 32,row15SourceSlice (256+i))=279011546847216 := by
  decide +kernel
private theorem row15Source9 : (∑ i∈Finset.range 32,row15SourceSlice (288+i))=276229095830512 := by
  decide +kernel
private theorem row15Source10 : (∑ i∈Finset.range 32,row15SourceSlice (320+i))=273442366033904 := by
  decide +kernel
private theorem row15Source11 : (∑ i∈Finset.range 32,row15SourceSlice (352+i))=270651357457392 := by
  decide +kernel
private theorem row15Source12 : (∑ i∈Finset.range 32,row15SourceSlice (384+i))=267856070100976 := by
  decide +kernel
private theorem row15Source13 : (∑ i∈Finset.range 32,row15SourceSlice (416+i))=265056503964656 := by
  decide +kernel
private theorem row15Source14 : (∑ i∈Finset.range 32,row15SourceSlice (448+i))=262252659048432 := by
  decide +kernel
private theorem row15Source15 : (∑ i∈Finset.range 32,row15SourceSlice (480+i))=259444535352304 := by
  decide +kernel
private theorem row15Source16 : (∑ i∈Finset.range 32,row15SourceSlice (512+i))=256632132876272 := by
  decide +kernel
private theorem row15Source17 : (∑ i∈Finset.range 32,row15SourceSlice (544+i))=253815451620336 := by
  decide +kernel
private theorem row15Source18 : (∑ i∈Finset.range 32,row15SourceSlice (576+i))=250994491584496 := by
  decide +kernel
private theorem row15Source19 : (∑ i∈Finset.range 32,row15SourceSlice (608+i))=248169252768752 := by
  decide +kernel
private theorem row15Source20 : (∑ i∈Finset.range 32,row15SourceSlice (640+i))=245339735173104 := by
  decide +kernel
private theorem row15Source21 : (∑ i∈Finset.range 32,row15SourceSlice (672+i))=242505938797552 := by
  decide +kernel
private theorem row15Source22 : (∑ i∈Finset.range 32,row15SourceSlice (704+i))=239667863642096 := by
  decide +kernel
private theorem row15Source23 : (∑ i∈Finset.range 32,row15SourceSlice (736+i))=236825509706736 := by
  decide +kernel
private theorem row15Source24 : (∑ i∈Finset.range 32,row15SourceSlice (768+i))=233979990409415 := by
  decide +kernel
private theorem row15Source25 : (∑ i∈Finset.range 23,row15SourceSlice (800+i))=162818304410978 := by
  decide +kernel

private theorem row15Source_count : fastShearCount 1048575 6377589463 822 5110 261156=6856439963415721 := by
  have p0 : (∑ i∈Finset.range 32,row15SourceSlice i)=301117118904304 := by simpa only [Nat.zero_add] using row15Source0
  have p1 : (∑ i∈Finset.range 64,row15SourceSlice i)=599486017031136 := join row15SourceSlice 32 32 301117118904304 298368898126832 p0 row15Source1
  have p2 : (∑ i∈Finset.range 96,row15SourceSlice i)=895102415600592 := join row15SourceSlice 64 32 599486017031136 295616398569456 p1 row15Source2
  have p3 : (∑ i∈Finset.range 128,row15SourceSlice i)=1187962035832768 := join row15SourceSlice 96 32 895102415600592 292859620232176 p2 row15Source3
  have p4 : (∑ i∈Finset.range 160,row15SourceSlice i)=1478060598947760 := join row15SourceSlice 128 32 1187962035832768 290098563114992 p3 row15Source4
  have p5 : (∑ i∈Finset.range 192,row15SourceSlice i)=1765393826165664 := join row15SourceSlice 160 32 1478060598947760 287333227217904 p4 row15Source5
  have p6 : (∑ i∈Finset.range 224,row15SourceSlice i)=2049957438706576 := join row15SourceSlice 192 32 1765393826165664 284563612540912 p5 row15Source6
  have p7 : (∑ i∈Finset.range 256,row15SourceSlice i)=2331747157790592 := join row15SourceSlice 224 32 2049957438706576 281789719084016 p6 row15Source7
  have p8 : (∑ i∈Finset.range 288,row15SourceSlice i)=2610758704637808 := join row15SourceSlice 256 32 2331747157790592 279011546847216 p7 row15Source8
  have p9 : (∑ i∈Finset.range 320,row15SourceSlice i)=2886987800468320 := join row15SourceSlice 288 32 2610758704637808 276229095830512 p8 row15Source9
  have p10 : (∑ i∈Finset.range 352,row15SourceSlice i)=3160430166502224 := join row15SourceSlice 320 32 2886987800468320 273442366033904 p9 row15Source10
  have p11 : (∑ i∈Finset.range 384,row15SourceSlice i)=3431081523959616 := join row15SourceSlice 352 32 3160430166502224 270651357457392 p10 row15Source11
  have p12 : (∑ i∈Finset.range 416,row15SourceSlice i)=3698937594060592 := join row15SourceSlice 384 32 3431081523959616 267856070100976 p11 row15Source12
  have p13 : (∑ i∈Finset.range 448,row15SourceSlice i)=3963994098025248 := join row15SourceSlice 416 32 3698937594060592 265056503964656 p12 row15Source13
  have p14 : (∑ i∈Finset.range 480,row15SourceSlice i)=4226246757073680 := join row15SourceSlice 448 32 3963994098025248 262252659048432 p13 row15Source14
  have p15 : (∑ i∈Finset.range 512,row15SourceSlice i)=4485691292425984 := join row15SourceSlice 480 32 4226246757073680 259444535352304 p14 row15Source15
  have p16 : (∑ i∈Finset.range 544,row15SourceSlice i)=4742323425302256 := join row15SourceSlice 512 32 4485691292425984 256632132876272 p15 row15Source16
  have p17 : (∑ i∈Finset.range 576,row15SourceSlice i)=4996138876922592 := join row15SourceSlice 544 32 4742323425302256 253815451620336 p16 row15Source17
  have p18 : (∑ i∈Finset.range 608,row15SourceSlice i)=5247133368507088 := join row15SourceSlice 576 32 4996138876922592 250994491584496 p17 row15Source18
  have p19 : (∑ i∈Finset.range 640,row15SourceSlice i)=5495302621275840 := join row15SourceSlice 608 32 5247133368507088 248169252768752 p18 row15Source19
  have p20 : (∑ i∈Finset.range 672,row15SourceSlice i)=5740642356448944 := join row15SourceSlice 640 32 5495302621275840 245339735173104 p19 row15Source20
  have p21 : (∑ i∈Finset.range 704,row15SourceSlice i)=5983148295246496 := join row15SourceSlice 672 32 5740642356448944 242505938797552 p20 row15Source21
  have p22 : (∑ i∈Finset.range 736,row15SourceSlice i)=6222816158888592 := join row15SourceSlice 704 32 5983148295246496 239667863642096 p21 row15Source22
  have p23 : (∑ i∈Finset.range 768,row15SourceSlice i)=6459641668595328 := join row15SourceSlice 736 32 6222816158888592 236825509706736 p22 row15Source23
  have p24 : (∑ i∈Finset.range 800,row15SourceSlice i)=6693621659004743 := join row15SourceSlice 768 32 6459641668595328 233979990409415 p23 row15Source24
  have p25 : (∑ i∈Finset.range 823,row15SourceSlice i)=6856439963415721 := join row15SourceSlice 800 23 6693621659004743 162818304410978 p24 row15Source25
  exact p25

private def row15CofactorSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityShear 1048575 6372079463 821 5106 261156 k r

private theorem row15Cofactor0 : (∑ i∈Finset.range 32,row15CofactorSlice (0+i))=300602585548784 := by
  decide +kernel
private theorem row15Cofactor1 : (∑ i∈Finset.range 32,row15CofactorSlice (32+i))=297856512250864 := by
  decide +kernel
private theorem row15Cofactor2 : (∑ i∈Finset.range 32,row15CofactorSlice (64+i))=295106160173040 := by
  decide +kernel
private theorem row15Cofactor3 : (∑ i∈Finset.range 32,row15CofactorSlice (96+i))=292351529315312 := by
  decide +kernel
private theorem row15Cofactor4 : (∑ i∈Finset.range 32,row15CofactorSlice (128+i))=289592619677680 := by
  decide +kernel
private theorem row15Cofactor5 : (∑ i∈Finset.range 32,row15CofactorSlice (160+i))=286829431260144 := by
  decide +kernel
private theorem row15Cofactor6 : (∑ i∈Finset.range 32,row15CofactorSlice (192+i))=284061964062704 := by
  decide +kernel
private theorem row15Cofactor7 : (∑ i∈Finset.range 32,row15CofactorSlice (224+i))=281290218085360 := by
  decide +kernel
private theorem row15Cofactor8 : (∑ i∈Finset.range 32,row15CofactorSlice (256+i))=278514193328112 := by
  decide +kernel
private theorem row15Cofactor9 : (∑ i∈Finset.range 32,row15CofactorSlice (288+i))=275733889790960 := by
  decide +kernel
private theorem row15Cofactor10 : (∑ i∈Finset.range 32,row15CofactorSlice (320+i))=272949307473904 := by
  decide +kernel
private theorem row15Cofactor11 : (∑ i∈Finset.range 32,row15CofactorSlice (352+i))=270160446376944 := by
  decide +kernel
private theorem row15Cofactor12 : (∑ i∈Finset.range 32,row15CofactorSlice (384+i))=267367306500080 := by
  decide +kernel
private theorem row15Cofactor13 : (∑ i∈Finset.range 32,row15CofactorSlice (416+i))=264569887843312 := by
  decide +kernel
private theorem row15Cofactor14 : (∑ i∈Finset.range 32,row15CofactorSlice (448+i))=261768190406640 := by
  decide +kernel
private theorem row15Cofactor15 : (∑ i∈Finset.range 32,row15CofactorSlice (480+i))=258962214190064 := by
  decide +kernel
private theorem row15Cofactor16 : (∑ i∈Finset.range 32,row15CofactorSlice (512+i))=256151959193584 := by
  decide +kernel
private theorem row15Cofactor17 : (∑ i∈Finset.range 32,row15CofactorSlice (544+i))=253337425417200 := by
  decide +kernel
private theorem row15Cofactor18 : (∑ i∈Finset.range 32,row15CofactorSlice (576+i))=250518612860912 := by
  decide +kernel
private theorem row15Cofactor19 : (∑ i∈Finset.range 32,row15CofactorSlice (608+i))=247695521524720 := by
  decide +kernel
private theorem row15Cofactor20 : (∑ i∈Finset.range 32,row15CofactorSlice (640+i))=244868151408624 := by
  decide +kernel
private theorem row15Cofactor21 : (∑ i∈Finset.range 32,row15CofactorSlice (672+i))=242036502512624 := by
  decide +kernel
private theorem row15Cofactor22 : (∑ i∈Finset.range 32,row15CofactorSlice (704+i))=239200574836720 := by
  decide +kernel
private theorem row15Cofactor23 : (∑ i∈Finset.range 32,row15CofactorSlice (736+i))=236360368380912 := by
  decide +kernel
private theorem row15Cofactor24 : (∑ i∈Finset.range 32,row15CofactorSlice (768+i))=233517158585058 := by
  decide +kernel
private theorem row15Cofactor25 : (∑ i∈Finset.range 22,row15CofactorSlice (800+i))=155302242055507 := by
  decide +kernel

private theorem row15Cofactor_count : fastShearCount 1048575 6372079463 821 5106 261156=6836704973059765 := by
  have p0 : (∑ i∈Finset.range 32,row15CofactorSlice i)=300602585548784 := by simpa only [Nat.zero_add] using row15Cofactor0
  have p1 : (∑ i∈Finset.range 64,row15CofactorSlice i)=598459097799648 := join row15CofactorSlice 32 32 300602585548784 297856512250864 p0 row15Cofactor1
  have p2 : (∑ i∈Finset.range 96,row15CofactorSlice i)=893565257972688 := join row15CofactorSlice 64 32 598459097799648 295106160173040 p1 row15Cofactor2
  have p3 : (∑ i∈Finset.range 128,row15CofactorSlice i)=1185916787288000 := join row15CofactorSlice 96 32 893565257972688 292351529315312 p2 row15Cofactor3
  have p4 : (∑ i∈Finset.range 160,row15CofactorSlice i)=1475509406965680 := join row15CofactorSlice 128 32 1185916787288000 289592619677680 p3 row15Cofactor4
  have p5 : (∑ i∈Finset.range 192,row15CofactorSlice i)=1762338838225824 := join row15CofactorSlice 160 32 1475509406965680 286829431260144 p4 row15Cofactor5
  have p6 : (∑ i∈Finset.range 224,row15CofactorSlice i)=2046400802288528 := join row15CofactorSlice 192 32 1762338838225824 284061964062704 p5 row15Cofactor6
  have p7 : (∑ i∈Finset.range 256,row15CofactorSlice i)=2327691020373888 := join row15CofactorSlice 224 32 2046400802288528 281290218085360 p6 row15Cofactor7
  have p8 : (∑ i∈Finset.range 288,row15CofactorSlice i)=2606205213702000 := join row15CofactorSlice 256 32 2327691020373888 278514193328112 p7 row15Cofactor8
  have p9 : (∑ i∈Finset.range 320,row15CofactorSlice i)=2881939103492960 := join row15CofactorSlice 288 32 2606205213702000 275733889790960 p8 row15Cofactor9
  have p10 : (∑ i∈Finset.range 352,row15CofactorSlice i)=3154888410966864 := join row15CofactorSlice 320 32 2881939103492960 272949307473904 p9 row15Cofactor10
  have p11 : (∑ i∈Finset.range 384,row15CofactorSlice i)=3425048857343808 := join row15CofactorSlice 352 32 3154888410966864 270160446376944 p10 row15Cofactor11
  have p12 : (∑ i∈Finset.range 416,row15CofactorSlice i)=3692416163843888 := join row15CofactorSlice 384 32 3425048857343808 267367306500080 p11 row15Cofactor12
  have p13 : (∑ i∈Finset.range 448,row15CofactorSlice i)=3956986051687200 := join row15CofactorSlice 416 32 3692416163843888 264569887843312 p12 row15Cofactor13
  have p14 : (∑ i∈Finset.range 480,row15CofactorSlice i)=4218754242093840 := join row15CofactorSlice 448 32 3956986051687200 261768190406640 p13 row15Cofactor14
  have p15 : (∑ i∈Finset.range 512,row15CofactorSlice i)=4477716456283904 := join row15CofactorSlice 480 32 4218754242093840 258962214190064 p14 row15Cofactor15
  have p16 : (∑ i∈Finset.range 544,row15CofactorSlice i)=4733868415477488 := join row15CofactorSlice 512 32 4477716456283904 256151959193584 p15 row15Cofactor16
  have p17 : (∑ i∈Finset.range 576,row15CofactorSlice i)=4987205840894688 := join row15CofactorSlice 544 32 4733868415477488 253337425417200 p16 row15Cofactor17
  have p18 : (∑ i∈Finset.range 608,row15CofactorSlice i)=5237724453755600 := join row15CofactorSlice 576 32 4987205840894688 250518612860912 p17 row15Cofactor18
  have p19 : (∑ i∈Finset.range 640,row15CofactorSlice i)=5485419975280320 := join row15CofactorSlice 608 32 5237724453755600 247695521524720 p18 row15Cofactor19
  have p20 : (∑ i∈Finset.range 672,row15CofactorSlice i)=5730288126688944 := join row15CofactorSlice 640 32 5485419975280320 244868151408624 p19 row15Cofactor20
  have p21 : (∑ i∈Finset.range 704,row15CofactorSlice i)=5972324629201568 := join row15CofactorSlice 672 32 5730288126688944 242036502512624 p20 row15Cofactor21
  have p22 : (∑ i∈Finset.range 736,row15CofactorSlice i)=6211525204038288 := join row15CofactorSlice 704 32 5972324629201568 239200574836720 p21 row15Cofactor22
  have p23 : (∑ i∈Finset.range 768,row15CofactorSlice i)=6447885572419200 := join row15CofactorSlice 736 32 6211525204038288 236360368380912 p22 row15Cofactor23
  have p24 : (∑ i∈Finset.range 800,row15CofactorSlice i)=6681402731004258 := join row15CofactorSlice 768 32 6447885572419200 233517158585058 p23 row15Cofactor24
  have p25 : (∑ i∈Finset.range 822,row15CofactorSlice i)=6836704973059765 := join row15CofactorSlice 800 22 6681402731004258 155302242055507 p24 row15Cofactor25
  exact p25

private def plan15 : ExteriorPlan := ⟨2000,822,264,10,265,5110⟩

private theorem row15_endpoint : plan15.numeric 1048575 5510000 1482269 2097152 241556 8721 261156 := by
  unfold ExteriorPlan.numeric
  dsimp only
  rw [show plan15.weight 1482269 2097152 241556 8721=6377589463 by decide,
    show 6377589463-5510000=6372079463 by decide,
    show plan15.s=822 by rfl, show plan15.J=5110 by rfl,
    show 822-1=821 by decide, show 5110-4=5106 by decide]
  rw [fastShearCount_eq _ _ _ _ _ (by decide),fastShearCount_eq _ _ _ _ _ (by decide),
    row15Source_count,row15Cofactor_count]
  simp only [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private def row16SourceSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityShear 1048575 6378753673 822 5110 262649 k r

private theorem row16Source0 : (∑ i∈Finset.range 32,row16SourceSlice (0+i))=301212319268368 := by
  decide +kernel
private theorem row16Source1 : (∑ i∈Finset.range 32,row16SourceSlice (32+i))=298464074029584 := by
  decide +kernel
private theorem row16Source2 : (∑ i∈Finset.range 32,row16SourceSlice (64+i))=295711525549584 := by
  decide +kernel
private theorem row16Source3 : (∑ i∈Finset.range 32,row16SourceSlice (96+i))=292954673828368 := by
  decide +kernel
private theorem row16Source4 : (∑ i∈Finset.range 32,row16SourceSlice (128+i))=290193518865936 := by
  decide +kernel
private theorem row16Source5 : (∑ i∈Finset.range 32,row16SourceSlice (160+i))=287428060662288 := by
  decide +kernel
private theorem row16Source6 : (∑ i∈Finset.range 32,row16SourceSlice (192+i))=284658299217424 := by
  decide +kernel
private theorem row16Source7 : (∑ i∈Finset.range 32,row16SourceSlice (224+i))=281884234531344 := by
  decide +kernel
private theorem row16Source8 : (∑ i∈Finset.range 32,row16SourceSlice (256+i))=279105866604048 := by
  decide +kernel
private theorem row16Source9 : (∑ i∈Finset.range 32,row16SourceSlice (288+i))=276323195435536 := by
  decide +kernel
private theorem row16Source10 : (∑ i∈Finset.range 32,row16SourceSlice (320+i))=273536221025808 := by
  decide +kernel
private theorem row16Source11 : (∑ i∈Finset.range 32,row16SourceSlice (352+i))=270744943374864 := by
  decide +kernel
private theorem row16Source12 : (∑ i∈Finset.range 32,row16SourceSlice (384+i))=267949362482704 := by
  decide +kernel
private theorem row16Source13 : (∑ i∈Finset.range 32,row16SourceSlice (416+i))=265149478349328 := by
  decide +kernel
private theorem row16Source14 : (∑ i∈Finset.range 32,row16SourceSlice (448+i))=262345290974736 := by
  decide +kernel
private theorem row16Source15 : (∑ i∈Finset.range 32,row16SourceSlice (480+i))=259536800358928 := by
  decide +kernel
private theorem row16Source16 : (∑ i∈Finset.range 32,row16SourceSlice (512+i))=256724006501904 := by
  decide +kernel
private theorem row16Source17 : (∑ i∈Finset.range 32,row16SourceSlice (544+i))=253906909403664 := by
  decide +kernel
private theorem row16Source18 : (∑ i∈Finset.range 32,row16SourceSlice (576+i))=251085509064208 := by
  decide +kernel
private theorem row16Source19 : (∑ i∈Finset.range 32,row16SourceSlice (608+i))=248259805483536 := by
  decide +kernel
private theorem row16Source20 : (∑ i∈Finset.range 32,row16SourceSlice (640+i))=245429798661648 := by
  decide +kernel
private theorem row16Source21 : (∑ i∈Finset.range 32,row16SourceSlice (672+i))=242595488598544 := by
  decide +kernel
private theorem row16Source22 : (∑ i∈Finset.range 32,row16SourceSlice (704+i))=239756875294224 := by
  decide +kernel
private theorem row16Source23 : (∑ i∈Finset.range 32,row16SourceSlice (736+i))=236913958748688 := by
  decide +kernel
private theorem row16Source24 : (∑ i∈Finset.range 32,row16SourceSlice (768+i))=234067853395157 := by
  decide +kernel
private theorem row16Source25 : (∑ i∈Finset.range 23,row16SourceSlice (800+i))=162879726380755 := by
  decide +kernel

private theorem row16Source_count : fastShearCount 1048575 6378753673 822 5110 262649=6858817796091176 := by
  have p0 : (∑ i∈Finset.range 32,row16SourceSlice i)=301212319268368 := by simpa only [Nat.zero_add] using row16Source0
  have p1 : (∑ i∈Finset.range 64,row16SourceSlice i)=599676393297952 := join row16SourceSlice 32 32 301212319268368 298464074029584 p0 row16Source1
  have p2 : (∑ i∈Finset.range 96,row16SourceSlice i)=895387918847536 := join row16SourceSlice 64 32 599676393297952 295711525549584 p1 row16Source2
  have p3 : (∑ i∈Finset.range 128,row16SourceSlice i)=1188342592675904 := join row16SourceSlice 96 32 895387918847536 292954673828368 p2 row16Source3
  have p4 : (∑ i∈Finset.range 160,row16SourceSlice i)=1478536111541840 := join row16SourceSlice 128 32 1188342592675904 290193518865936 p3 row16Source4
  have p5 : (∑ i∈Finset.range 192,row16SourceSlice i)=1765964172204128 := join row16SourceSlice 160 32 1478536111541840 287428060662288 p4 row16Source5
  have p6 : (∑ i∈Finset.range 224,row16SourceSlice i)=2050622471421552 := join row16SourceSlice 192 32 1765964172204128 284658299217424 p5 row16Source6
  have p7 : (∑ i∈Finset.range 256,row16SourceSlice i)=2332506705952896 := join row16SourceSlice 224 32 2050622471421552 281884234531344 p6 row16Source7
  have p8 : (∑ i∈Finset.range 288,row16SourceSlice i)=2611612572556944 := join row16SourceSlice 256 32 2332506705952896 279105866604048 p7 row16Source8
  have p9 : (∑ i∈Finset.range 320,row16SourceSlice i)=2887935767992480 := join row16SourceSlice 288 32 2611612572556944 276323195435536 p8 row16Source9
  have p10 : (∑ i∈Finset.range 352,row16SourceSlice i)=3161471989018288 := join row16SourceSlice 320 32 2887935767992480 273536221025808 p9 row16Source10
  have p11 : (∑ i∈Finset.range 384,row16SourceSlice i)=3432216932393152 := join row16SourceSlice 352 32 3161471989018288 270744943374864 p10 row16Source11
  have p12 : (∑ i∈Finset.range 416,row16SourceSlice i)=3700166294875856 := join row16SourceSlice 384 32 3432216932393152 267949362482704 p11 row16Source12
  have p13 : (∑ i∈Finset.range 448,row16SourceSlice i)=3965315773225184 := join row16SourceSlice 416 32 3700166294875856 265149478349328 p12 row16Source13
  have p14 : (∑ i∈Finset.range 480,row16SourceSlice i)=4227661064199920 := join row16SourceSlice 448 32 3965315773225184 262345290974736 p13 row16Source14
  have p15 : (∑ i∈Finset.range 512,row16SourceSlice i)=4487197864558848 := join row16SourceSlice 480 32 4227661064199920 259536800358928 p14 row16Source15
  have p16 : (∑ i∈Finset.range 544,row16SourceSlice i)=4743921871060752 := join row16SourceSlice 512 32 4487197864558848 256724006501904 p15 row16Source16
  have p17 : (∑ i∈Finset.range 576,row16SourceSlice i)=4997828780464416 := join row16SourceSlice 544 32 4743921871060752 253906909403664 p16 row16Source17
  have p18 : (∑ i∈Finset.range 608,row16SourceSlice i)=5248914289528624 := join row16SourceSlice 576 32 4997828780464416 251085509064208 p17 row16Source18
  have p19 : (∑ i∈Finset.range 640,row16SourceSlice i)=5497174095012160 := join row16SourceSlice 608 32 5248914289528624 248259805483536 p18 row16Source19
  have p20 : (∑ i∈Finset.range 672,row16SourceSlice i)=5742603893673808 := join row16SourceSlice 640 32 5497174095012160 245429798661648 p19 row16Source20
  have p21 : (∑ i∈Finset.range 704,row16SourceSlice i)=5985199382272352 := join row16SourceSlice 672 32 5742603893673808 242595488598544 p20 row16Source21
  have p22 : (∑ i∈Finset.range 736,row16SourceSlice i)=6224956257566576 := join row16SourceSlice 704 32 5985199382272352 239756875294224 p21 row16Source22
  have p23 : (∑ i∈Finset.range 768,row16SourceSlice i)=6461870216315264 := join row16SourceSlice 736 32 6224956257566576 236913958748688 p22 row16Source23
  have p24 : (∑ i∈Finset.range 800,row16SourceSlice i)=6695938069710421 := join row16SourceSlice 768 32 6461870216315264 234067853395157 p23 row16Source24
  have p25 : (∑ i∈Finset.range 823,row16SourceSlice i)=6858817796091176 := join row16SourceSlice 800 23 6695938069710421 162879726380755 p24 row16Source25
  exact p25

private def row16CofactorSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityShear 1048575 6373243673 821 5106 262649 k r

private theorem row16Cofactor0 : (∑ i∈Finset.range 32,row16CofactorSlice (0+i))=300697711403408 := by
  decide +kernel
private theorem row16Cofactor1 : (∑ i∈Finset.range 32,row16CofactorSlice (32+i))=297951613644176 := by
  decide +kernel
private theorem row16Cofactor2 : (∑ i∈Finset.range 32,row16CofactorSlice (64+i))=295201212643728 := by
  decide +kernel
private theorem row16Cofactor3 : (∑ i∈Finset.range 32,row16CofactorSlice (96+i))=292446508402064 := by
  decide +kernel
private theorem row16Cofactor4 : (∑ i∈Finset.range 32,row16CofactorSlice (128+i))=289687500919184 := by
  decide +kernel
private theorem row16Cofactor5 : (∑ i∈Finset.range 32,row16CofactorSlice (160+i))=286924190195088 := by
  decide +kernel
private theorem row16Cofactor6 : (∑ i∈Finset.range 32,row16CofactorSlice (192+i))=284156576229776 := by
  decide +kernel
private theorem row16Cofactor7 : (∑ i∈Finset.range 32,row16CofactorSlice (224+i))=281384659023248 := by
  decide +kernel
private theorem row16Cofactor8 : (∑ i∈Finset.range 32,row16CofactorSlice (256+i))=278608438575504 := by
  decide +kernel
private theorem row16Cofactor9 : (∑ i∈Finset.range 32,row16CofactorSlice (288+i))=275827914886544 := by
  decide +kernel
private theorem row16Cofactor10 : (∑ i∈Finset.range 32,row16CofactorSlice (320+i))=273043087956368 := by
  decide +kernel
private theorem row16Cofactor11 : (∑ i∈Finset.range 32,row16CofactorSlice (352+i))=270253957784976 := by
  decide +kernel
private theorem row16Cofactor12 : (∑ i∈Finset.range 32,row16CofactorSlice (384+i))=267460524372368 := by
  decide +kernel
private theorem row16Cofactor13 : (∑ i∈Finset.range 32,row16CofactorSlice (416+i))=264662787718544 := by
  decide +kernel
private theorem row16Cofactor14 : (∑ i∈Finset.range 32,row16CofactorSlice (448+i))=261860747823504 := by
  decide +kernel
private theorem row16Cofactor15 : (∑ i∈Finset.range 32,row16CofactorSlice (480+i))=259054404687248 := by
  decide +kernel
private theorem row16Cofactor16 : (∑ i∈Finset.range 32,row16CofactorSlice (512+i))=256243758309776 := by
  decide +kernel
private theorem row16Cofactor17 : (∑ i∈Finset.range 32,row16CofactorSlice (544+i))=253428808691088 := by
  decide +kernel
private theorem row16Cofactor18 : (∑ i∈Finset.range 32,row16CofactorSlice (576+i))=250609555831184 := by
  decide +kernel
private theorem row16Cofactor19 : (∑ i∈Finset.range 32,row16CofactorSlice (608+i))=247785999730064 := by
  decide +kernel
private theorem row16Cofactor20 : (∑ i∈Finset.range 32,row16CofactorSlice (640+i))=244958140387728 := by
  decide +kernel
private theorem row16Cofactor21 : (∑ i∈Finset.range 32,row16CofactorSlice (672+i))=242125977804176 := by
  decide +kernel
private theorem row16Cofactor22 : (∑ i∈Finset.range 32,row16CofactorSlice (704+i))=239289511979408 := by
  decide +kernel
private theorem row16Cofactor23 : (∑ i∈Finset.range 32,row16CofactorSlice (736+i))=236448742913424 := by
  decide +kernel
private theorem row16Cofactor24 : (∑ i∈Finset.range 32,row16CofactorSlice (768+i))=233604947032144 := by
  decide +kernel
private theorem row16Cofactor25 : (∑ i∈Finset.range 22,row16CofactorSlice (800+i))=155360890331256 := by
  decide +kernel

private theorem row16Cofactor_count : fastShearCount 1048575 6373243673 821 5106 262649=6839078169275976 := by
  have p0 : (∑ i∈Finset.range 32,row16CofactorSlice i)=300697711403408 := by simpa only [Nat.zero_add] using row16Cofactor0
  have p1 : (∑ i∈Finset.range 64,row16CofactorSlice i)=598649325047584 := join row16CofactorSlice 32 32 300697711403408 297951613644176 p0 row16Cofactor1
  have p2 : (∑ i∈Finset.range 96,row16CofactorSlice i)=893850537691312 := join row16CofactorSlice 64 32 598649325047584 295201212643728 p1 row16Cofactor2
  have p3 : (∑ i∈Finset.range 128,row16CofactorSlice i)=1186297046093376 := join row16CofactorSlice 96 32 893850537691312 292446508402064 p2 row16Cofactor3
  have p4 : (∑ i∈Finset.range 160,row16CofactorSlice i)=1475984547012560 := join row16CofactorSlice 128 32 1186297046093376 289687500919184 p3 row16Cofactor4
  have p5 : (∑ i∈Finset.range 192,row16CofactorSlice i)=1762908737207648 := join row16CofactorSlice 160 32 1475984547012560 286924190195088 p4 row16Cofactor5
  have p6 : (∑ i∈Finset.range 224,row16CofactorSlice i)=2047065313437424 := join row16CofactorSlice 192 32 1762908737207648 284156576229776 p5 row16Cofactor6
  have p7 : (∑ i∈Finset.range 256,row16CofactorSlice i)=2328449972460672 := join row16CofactorSlice 224 32 2047065313437424 281384659023248 p6 row16Cofactor7
  have p8 : (∑ i∈Finset.range 288,row16CofactorSlice i)=2607058411036176 := join row16CofactorSlice 256 32 2328449972460672 278608438575504 p7 row16Cofactor8
  have p9 : (∑ i∈Finset.range 320,row16CofactorSlice i)=2882886325922720 := join row16CofactorSlice 288 32 2607058411036176 275827914886544 p8 row16Cofactor9
  have p10 : (∑ i∈Finset.range 352,row16CofactorSlice i)=3155929413879088 := join row16CofactorSlice 320 32 2882886325922720 273043087956368 p9 row16Cofactor10
  have p11 : (∑ i∈Finset.range 384,row16CofactorSlice i)=3426183371664064 := join row16CofactorSlice 352 32 3155929413879088 270253957784976 p10 row16Cofactor11
  have p12 : (∑ i∈Finset.range 416,row16CofactorSlice i)=3693643896036432 := join row16CofactorSlice 384 32 3426183371664064 267460524372368 p11 row16Cofactor12
  have p13 : (∑ i∈Finset.range 448,row16CofactorSlice i)=3958306683754976 := join row16CofactorSlice 416 32 3693643896036432 264662787718544 p12 row16Cofactor13
  have p14 : (∑ i∈Finset.range 480,row16CofactorSlice i)=4220167431578480 := join row16CofactorSlice 448 32 3958306683754976 261860747823504 p13 row16Cofactor14
  have p15 : (∑ i∈Finset.range 512,row16CofactorSlice i)=4479221836265728 := join row16CofactorSlice 480 32 4220167431578480 259054404687248 p14 row16Cofactor15
  have p16 : (∑ i∈Finset.range 544,row16CofactorSlice i)=4735465594575504 := join row16CofactorSlice 512 32 4479221836265728 256243758309776 p15 row16Cofactor16
  have p17 : (∑ i∈Finset.range 576,row16CofactorSlice i)=4988894403266592 := join row16CofactorSlice 544 32 4735465594575504 253428808691088 p16 row16Cofactor17
  have p18 : (∑ i∈Finset.range 608,row16CofactorSlice i)=5239503959097776 := join row16CofactorSlice 576 32 4988894403266592 250609555831184 p17 row16Cofactor18
  have p19 : (∑ i∈Finset.range 640,row16CofactorSlice i)=5487289958827840 := join row16CofactorSlice 608 32 5239503959097776 247785999730064 p18 row16Cofactor19
  have p20 : (∑ i∈Finset.range 672,row16CofactorSlice i)=5732248099215568 := join row16CofactorSlice 640 32 5487289958827840 244958140387728 p19 row16Cofactor20
  have p21 : (∑ i∈Finset.range 704,row16CofactorSlice i)=5974374077019744 := join row16CofactorSlice 672 32 5732248099215568 242125977804176 p20 row16Cofactor21
  have p22 : (∑ i∈Finset.range 736,row16CofactorSlice i)=6213663588999152 := join row16CofactorSlice 704 32 5974374077019744 239289511979408 p21 row16Cofactor22
  have p23 : (∑ i∈Finset.range 768,row16CofactorSlice i)=6450112331912576 := join row16CofactorSlice 736 32 6213663588999152 236448742913424 p22 row16Cofactor23
  have p24 : (∑ i∈Finset.range 800,row16CofactorSlice i)=6683717278944720 := join row16CofactorSlice 768 32 6450112331912576 233604947032144 p23 row16Cofactor24
  have p25 : (∑ i∈Finset.range 822,row16CofactorSlice i)=6839078169275976 := join row16CofactorSlice 800 22 6683717278944720 155360890331256 p24 row16Cofactor25
  exact p25

private def plan16 : ExteriorPlan := ⟨2000,822,264,10,265,5110⟩

private theorem row16_endpoint : plan16.numeric 1048575 5510000 1482269 2097152 243794 8764 262649 := by
  unfold ExteriorPlan.numeric
  dsimp only
  rw [show plan16.weight 1482269 2097152 243794 8764=6378753673 by decide,
    show 6378753673-5510000=6373243673 by decide,
    show plan16.s=822 by rfl, show plan16.J=5110 by rfl,
    show 822-1=821 by decide, show 5110-4=5106 by decide]
  rw [fastShearCount_eq _ _ _ _ _ (by decide),fastShearCount_eq _ _ _ _ _ (by decide),
    row16Source_count,row16Cofactor_count]
  simp only [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private def row17SourceSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityShear 1048575 6379918413 822 5110 264141 k r

private theorem row17Source0 : (∑ i∈Finset.range 32,row17SourceSlice (0+i))=301307562976432 := by
  decide +kernel
private theorem row17Source1 : (∑ i∈Finset.range 32,row17SourceSlice (32+i))=298559293292720 := by
  decide +kernel
private theorem row17Source2 : (∑ i∈Finset.range 32,row17SourceSlice (64+i))=295806695922864 := by
  decide +kernel
private theorem row17Source3 : (∑ i∈Finset.range 32,row17SourceSlice (96+i))=293049770866864 := by
  decide +kernel
private theorem row17Source4 : (∑ i∈Finset.range 32,row17SourceSlice (128+i))=290288518124720 := by
  decide +kernel
private theorem row17Source5 : (∑ i∈Finset.range 32,row17SourceSlice (160+i))=287522937696432 := by
  decide +kernel
private theorem row17Source6 : (∑ i∈Finset.range 32,row17SourceSlice (192+i))=284753029582000 := by
  decide +kernel
private theorem row17Source7 : (∑ i∈Finset.range 32,row17SourceSlice (224+i))=281978793781424 := by
  decide +kernel
private theorem row17Source8 : (∑ i∈Finset.range 32,row17SourceSlice (256+i))=279200230294704 := by
  decide +kernel
private theorem row17Source9 : (∑ i∈Finset.range 32,row17SourceSlice (288+i))=276417339121840 := by
  decide +kernel
private theorem row17Source10 : (∑ i∈Finset.range 32,row17SourceSlice (320+i))=273630120262832 := by
  decide +kernel
private theorem row17Source11 : (∑ i∈Finset.range 32,row17SourceSlice (352+i))=270838573717680 := by
  decide +kernel
private theorem row17Source12 : (∑ i∈Finset.range 32,row17SourceSlice (384+i))=268042699486384 := by
  decide +kernel
private theorem row17Source13 : (∑ i∈Finset.range 32,row17SourceSlice (416+i))=265242497568944 := by
  decide +kernel
private theorem row17Source14 : (∑ i∈Finset.range 32,row17SourceSlice (448+i))=262437967965360 := by
  decide +kernel
private theorem row17Source15 : (∑ i∈Finset.range 32,row17SourceSlice (480+i))=259629110675632 := by
  decide +kernel
private theorem row17Source16 : (∑ i∈Finset.range 32,row17SourceSlice (512+i))=256815925699760 := by
  decide +kernel
private theorem row17Source17 : (∑ i∈Finset.range 32,row17SourceSlice (544+i))=253998413037744 := by
  decide +kernel
private theorem row17Source18 : (∑ i∈Finset.range 32,row17SourceSlice (576+i))=251176572689584 := by
  decide +kernel
private theorem row17Source19 : (∑ i∈Finset.range 32,row17SourceSlice (608+i))=248350404655280 := by
  decide +kernel
private theorem row17Source20 : (∑ i∈Finset.range 32,row17SourceSlice (640+i))=245519908934832 := by
  decide +kernel
private theorem row17Source21 : (∑ i∈Finset.range 32,row17SourceSlice (672+i))=242685085528240 := by
  decide +kernel
private theorem row17Source22 : (∑ i∈Finset.range 32,row17SourceSlice (704+i))=239845934435504 := by
  decide +kernel
private theorem row17Source23 : (∑ i∈Finset.range 32,row17SourceSlice (736+i))=237002455656624 := by
  decide +kernel
private theorem row17Source24 : (∑ i∈Finset.range 32,row17SourceSlice (768+i))=234155764488145 := by
  decide +kernel
private theorem row17Source25 : (∑ i∈Finset.range 23,row17SourceSlice (800+i))=162941182038893 := by
  decide +kernel

private theorem row17Source_count : fastShearCount 1048575 6379918413 822 5110 264141=6861196788501438 := by
  have p0 : (∑ i∈Finset.range 32,row17SourceSlice i)=301307562976432 := by simpa only [Nat.zero_add] using row17Source0
  have p1 : (∑ i∈Finset.range 64,row17SourceSlice i)=599866856269152 := join row17SourceSlice 32 32 301307562976432 298559293292720 p0 row17Source1
  have p2 : (∑ i∈Finset.range 96,row17SourceSlice i)=895673552192016 := join row17SourceSlice 64 32 599866856269152 295806695922864 p1 row17Source2
  have p3 : (∑ i∈Finset.range 128,row17SourceSlice i)=1188723323058880 := join row17SourceSlice 96 32 895673552192016 293049770866864 p2 row17Source3
  have p4 : (∑ i∈Finset.range 160,row17SourceSlice i)=1479011841183600 := join row17SourceSlice 128 32 1188723323058880 290288518124720 p3 row17Source4
  have p5 : (∑ i∈Finset.range 192,row17SourceSlice i)=1766534778880032 := join row17SourceSlice 160 32 1479011841183600 287522937696432 p4 row17Source5
  have p6 : (∑ i∈Finset.range 224,row17SourceSlice i)=2051287808462032 := join row17SourceSlice 192 32 1766534778880032 284753029582000 p5 row17Source6
  have p7 : (∑ i∈Finset.range 256,row17SourceSlice i)=2333266602243456 := join row17SourceSlice 224 32 2051287808462032 281978793781424 p6 row17Source7
  have p8 : (∑ i∈Finset.range 288,row17SourceSlice i)=2612466832538160 := join row17SourceSlice 256 32 2333266602243456 279200230294704 p7 row17Source8
  have p9 : (∑ i∈Finset.range 320,row17SourceSlice i)=2888884171660000 := join row17SourceSlice 288 32 2612466832538160 276417339121840 p8 row17Source9
  have p10 : (∑ i∈Finset.range 352,row17SourceSlice i)=3162514291922832 := join row17SourceSlice 320 32 2888884171660000 273630120262832 p9 row17Source10
  have p11 : (∑ i∈Finset.range 384,row17SourceSlice i)=3433352865640512 := join row17SourceSlice 352 32 3162514291922832 270838573717680 p10 row17Source11
  have p12 : (∑ i∈Finset.range 416,row17SourceSlice i)=3701395565126896 := join row17SourceSlice 384 32 3433352865640512 268042699486384 p11 row17Source12
  have p13 : (∑ i∈Finset.range 448,row17SourceSlice i)=3966638062695840 := join row17SourceSlice 416 32 3701395565126896 265242497568944 p12 row17Source13
  have p14 : (∑ i∈Finset.range 480,row17SourceSlice i)=4229076030661200 := join row17SourceSlice 448 32 3966638062695840 262437967965360 p13 row17Source14
  have p15 : (∑ i∈Finset.range 512,row17SourceSlice i)=4488705141336832 := join row17SourceSlice 480 32 4229076030661200 259629110675632 p14 row17Source15
  have p16 : (∑ i∈Finset.range 544,row17SourceSlice i)=4745521067036592 := join row17SourceSlice 512 32 4488705141336832 256815925699760 p15 row17Source16
  have p17 : (∑ i∈Finset.range 576,row17SourceSlice i)=4999519480074336 := join row17SourceSlice 544 32 4745521067036592 253998413037744 p16 row17Source17
  have p18 : (∑ i∈Finset.range 608,row17SourceSlice i)=5250696052763920 := join row17SourceSlice 576 32 4999519480074336 251176572689584 p17 row17Source18
  have p19 : (∑ i∈Finset.range 640,row17SourceSlice i)=5499046457419200 := join row17SourceSlice 608 32 5250696052763920 248350404655280 p18 row17Source19
  have p20 : (∑ i∈Finset.range 672,row17SourceSlice i)=5744566366354032 := join row17SourceSlice 640 32 5499046457419200 245519908934832 p19 row17Source20
  have p21 : (∑ i∈Finset.range 704,row17SourceSlice i)=5987251451882272 := join row17SourceSlice 672 32 5744566366354032 242685085528240 p20 row17Source21
  have p22 : (∑ i∈Finset.range 736,row17SourceSlice i)=6227097386317776 := join row17SourceSlice 704 32 5987251451882272 239845934435504 p21 row17Source22
  have p23 : (∑ i∈Finset.range 768,row17SourceSlice i)=6464099841974400 := join row17SourceSlice 736 32 6227097386317776 237002455656624 p22 row17Source23
  have p24 : (∑ i∈Finset.range 800,row17SourceSlice i)=6698255606462545 := join row17SourceSlice 768 32 6464099841974400 234155764488145 p23 row17Source24
  have p25 : (∑ i∈Finset.range 823,row17SourceSlice i)=6861196788501438 := join row17SourceSlice 800 23 6698255606462545 162941182038893 p24 row17Source25
  exact p25

private def row17CofactorSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityShear 1048575 6374408413 821 5106 264141 k r

private theorem row17Cofactor0 : (∑ i∈Finset.range 32,row17CofactorSlice (0+i))=300792880568112 := by
  decide +kernel
private theorem row17Cofactor1 : (∑ i∈Finset.range 32,row17CofactorSlice (32+i))=298046758363952 := by
  decide +kernel
private theorem row17Cofactor2 : (∑ i∈Finset.range 32,row17CofactorSlice (64+i))=295296308473648 := by
  decide +kernel
private theorem row17Cofactor3 : (∑ i∈Finset.range 32,row17CofactorSlice (96+i))=292541530897200 := by
  decide +kernel
private theorem row17Cofactor4 : (∑ i∈Finset.range 32,row17CofactorSlice (128+i))=289782425634608 := by
  decide +kernel
private theorem row17Cofactor5 : (∑ i∈Finset.range 32,row17CofactorSlice (160+i))=287018992685872 := by
  decide +kernel
private theorem row17Cofactor6 : (∑ i∈Finset.range 32,row17CofactorSlice (192+i))=284251232050992 := by
  decide +kernel
private theorem row17Cofactor7 : (∑ i∈Finset.range 32,row17CofactorSlice (224+i))=281479143729968 := by
  decide +kernel
private theorem row17Cofactor8 : (∑ i∈Finset.range 32,row17CofactorSlice (256+i))=278702727722800 := by
  decide +kernel
private theorem row17Cofactor9 : (∑ i∈Finset.range 32,row17CofactorSlice (288+i))=275921984029488 := by
  decide +kernel
private theorem row17Cofactor10 : (∑ i∈Finset.range 32,row17CofactorSlice (320+i))=273136912650032 := by
  decide +kernel
private theorem row17Cofactor11 : (∑ i∈Finset.range 32,row17CofactorSlice (352+i))=270347513584432 := by
  decide +kernel
private theorem row17Cofactor12 : (∑ i∈Finset.range 32,row17CofactorSlice (384+i))=267553786832688 := by
  decide +kernel
private theorem row17Cofactor13 : (∑ i∈Finset.range 32,row17CofactorSlice (416+i))=264755732394800 := by
  decide +kernel
private theorem row17Cofactor14 : (∑ i∈Finset.range 32,row17CofactorSlice (448+i))=261953350270768 := by
  decide +kernel
private theorem row17Cofactor15 : (∑ i∈Finset.range 32,row17CofactorSlice (480+i))=259146640460592 := by
  decide +kernel
private theorem row17Cofactor16 : (∑ i∈Finset.range 32,row17CofactorSlice (512+i))=256335602964272 := by
  decide +kernel
private theorem row17Cofactor17 : (∑ i∈Finset.range 32,row17CofactorSlice (544+i))=253520237781808 := by
  decide +kernel
private theorem row17Cofactor18 : (∑ i∈Finset.range 32,row17CofactorSlice (576+i))=250700544913200 := by
  decide +kernel
private theorem row17Cofactor19 : (∑ i∈Finset.range 32,row17CofactorSlice (608+i))=247876524358448 := by
  decide +kernel
private theorem row17Cofactor20 : (∑ i∈Finset.range 32,row17CofactorSlice (640+i))=245048176117552 := by
  decide +kernel
private theorem row17Cofactor21 : (∑ i∈Finset.range 32,row17CofactorSlice (672+i))=242215500190512 := by
  decide +kernel
private theorem row17Cofactor22 : (∑ i∈Finset.range 32,row17CofactorSlice (704+i))=239378496577328 := by
  decide +kernel
private theorem row17Cofactor23 : (∑ i∈Finset.range 32,row17CofactorSlice (736+i))=236537165278000 := by
  decide +kernel
private theorem row17Cofactor24 : (∑ i∈Finset.range 32,row17CofactorSlice (768+i))=233692783538168 := by
  decide +kernel
private theorem row17Cofactor25 : (∑ i∈Finset.range 22,row17CofactorSlice (800+i))=155419570764112 := by
  decide +kernel

private theorem row17Cofactor_count : fastShearCount 1048575 6374408413 821 5106 264141=6841452522833352 := by
  have p0 : (∑ i∈Finset.range 32,row17CofactorSlice i)=300792880568112 := by simpa only [Nat.zero_add] using row17Cofactor0
  have p1 : (∑ i∈Finset.range 64,row17CofactorSlice i)=598839638932064 := join row17CofactorSlice 32 32 300792880568112 298046758363952 p0 row17Cofactor1
  have p2 : (∑ i∈Finset.range 96,row17CofactorSlice i)=894135947405712 := join row17CofactorSlice 64 32 598839638932064 295296308473648 p1 row17Cofactor2
  have p3 : (∑ i∈Finset.range 128,row17CofactorSlice i)=1186677478302912 := join row17CofactorSlice 96 32 894135947405712 292541530897200 p2 row17Cofactor3
  have p4 : (∑ i∈Finset.range 160,row17CofactorSlice i)=1476459903937520 := join row17CofactorSlice 128 32 1186677478302912 289782425634608 p3 row17Cofactor4
  have p5 : (∑ i∈Finset.range 192,row17CofactorSlice i)=1763478896623392 := join row17CofactorSlice 160 32 1476459903937520 287018992685872 p4 row17Cofactor5
  have p6 : (∑ i∈Finset.range 224,row17CofactorSlice i)=2047730128674384 := join row17CofactorSlice 192 32 1763478896623392 284251232050992 p5 row17Cofactor6
  have p7 : (∑ i∈Finset.range 256,row17CofactorSlice i)=2329209272404352 := join row17CofactorSlice 224 32 2047730128674384 281479143729968 p6 row17Cofactor7
  have p8 : (∑ i∈Finset.range 288,row17CofactorSlice i)=2607912000127152 := join row17CofactorSlice 256 32 2329209272404352 278702727722800 p7 row17Cofactor8
  have p9 : (∑ i∈Finset.range 320,row17CofactorSlice i)=2883833984156640 := join row17CofactorSlice 288 32 2607912000127152 275921984029488 p8 row17Cofactor9
  have p10 : (∑ i∈Finset.range 352,row17CofactorSlice i)=3156970896806672 := join row17CofactorSlice 320 32 2883833984156640 273136912650032 p9 row17Cofactor10
  have p11 : (∑ i∈Finset.range 384,row17CofactorSlice i)=3427318410391104 := join row17CofactorSlice 352 32 3156970896806672 270347513584432 p10 row17Cofactor11
  have p12 : (∑ i∈Finset.range 416,row17CofactorSlice i)=3694872197223792 := join row17CofactorSlice 384 32 3427318410391104 267553786832688 p11 row17Cofactor12
  have p13 : (∑ i∈Finset.range 448,row17CofactorSlice i)=3959627929618592 := join row17CofactorSlice 416 32 3694872197223792 264755732394800 p12 row17Cofactor13
  have p14 : (∑ i∈Finset.range 480,row17CofactorSlice i)=4221581279889360 := join row17CofactorSlice 448 32 3959627929618592 261953350270768 p13 row17Cofactor14
  have p15 : (∑ i∈Finset.range 512,row17CofactorSlice i)=4480727920349952 := join row17CofactorSlice 480 32 4221581279889360 259146640460592 p14 row17Cofactor15
  have p16 : (∑ i∈Finset.range 544,row17CofactorSlice i)=4737063523314224 := join row17CofactorSlice 512 32 4480727920349952 256335602964272 p15 row17Cofactor16
  have p17 : (∑ i∈Finset.range 576,row17CofactorSlice i)=4990583761096032 := join row17CofactorSlice 544 32 4737063523314224 253520237781808 p16 row17Cofactor17
  have p18 : (∑ i∈Finset.range 608,row17CofactorSlice i)=5241284306009232 := join row17CofactorSlice 576 32 4990583761096032 250700544913200 p17 row17Cofactor18
  have p19 : (∑ i∈Finset.range 640,row17CofactorSlice i)=5489160830367680 := join row17CofactorSlice 608 32 5241284306009232 247876524358448 p18 row17Cofactor19
  have p20 : (∑ i∈Finset.range 672,row17CofactorSlice i)=5734209006485232 := join row17CofactorSlice 640 32 5489160830367680 245048176117552 p19 row17Cofactor20
  have p21 : (∑ i∈Finset.range 704,row17CofactorSlice i)=5976424506675744 := join row17CofactorSlice 672 32 5734209006485232 242215500190512 p20 row17Cofactor21
  have p22 : (∑ i∈Finset.range 736,row17CofactorSlice i)=6215803003253072 := join row17CofactorSlice 704 32 5976424506675744 239378496577328 p21 row17Cofactor22
  have p23 : (∑ i∈Finset.range 768,row17CofactorSlice i)=6452340168531072 := join row17CofactorSlice 736 32 6215803003253072 236537165278000 p22 row17Cofactor23
  have p24 : (∑ i∈Finset.range 800,row17CofactorSlice i)=6686032952069240 := join row17CofactorSlice 768 32 6452340168531072 233692783538168 p23 row17Cofactor24
  have p25 : (∑ i∈Finset.range 822,row17CofactorSlice i)=6841452522833352 := join row17CofactorSlice 800 22 6686032952069240 155419570764112 p24 row17Cofactor25
  exact p25

private def plan17 : ExteriorPlan := ⟨2000,822,264,10,265,5110⟩

private theorem row17_endpoint : plan17.numeric 1048575 5510000 1482269 2097152 246033 8807 264141 := by
  unfold ExteriorPlan.numeric
  dsimp only
  rw [show plan17.weight 1482269 2097152 246033 8807=6379918413 by decide,
    show 6379918413-5510000=6374408413 by decide,
    show plan17.s=822 by rfl, show plan17.J=5110 by rfl,
    show 822-1=821 by decide, show 5110-4=5106 by decide]
  rw [fastShearCount_eq _ _ _ _ _ (by decide),fastShearCount_eq _ _ _ _ _ (by decide),
    row17Source_count,row17Cofactor_count]
  simp only [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private def row18SourceSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityShear 1048575 6381083133 822 5110 264888 k r

private theorem row18Source0 : (∑ i∈Finset.range 32,row18SourceSlice (0+i))=301402807081328 := by
  decide +kernel
private theorem row18Source1 : (∑ i∈Finset.range 32,row18SourceSlice (32+i))=298654525158768 := by
  decide +kernel
private theorem row18Source2 : (∑ i∈Finset.range 32,row18SourceSlice (64+i))=295901903311216 := by
  decide +kernel
private theorem row18Source3 : (∑ i∈Finset.range 32,row18SourceSlice (96+i))=293144941538672 := by
  decide +kernel
private theorem row18Source4 : (∑ i∈Finset.range 32,row18SourceSlice (128+i))=290383639841136 := by
  decide +kernel
private theorem row18Source5 : (∑ i∈Finset.range 32,row18SourceSlice (160+i))=287617998218608 := by
  decide +kernel
private theorem row18Source6 : (∑ i∈Finset.range 32,row18SourceSlice (192+i))=284848016671088 := by
  decide +kernel
private theorem row18Source7 : (∑ i∈Finset.range 32,row18SourceSlice (224+i))=282073695198576 := by
  decide +kernel
private theorem row18Source8 : (∑ i∈Finset.range 32,row18SourceSlice (256+i))=279295033801072 := by
  decide +kernel
private theorem row18Source9 : (∑ i∈Finset.range 32,row18SourceSlice (288+i))=276512032478576 := by
  decide +kernel
private theorem row18Source10 : (∑ i∈Finset.range 32,row18SourceSlice (320+i))=273724691231088 := by
  decide +kernel
private theorem row18Source11 : (∑ i∈Finset.range 32,row18SourceSlice (352+i))=270933010058608 := by
  decide +kernel
private theorem row18Source12 : (∑ i∈Finset.range 32,row18SourceSlice (384+i))=268136988961136 := by
  decide +kernel
private theorem row18Source13 : (∑ i∈Finset.range 32,row18SourceSlice (416+i))=265336627938672 := by
  decide +kernel
private theorem row18Source14 : (∑ i∈Finset.range 32,row18SourceSlice (448+i))=262531926991216 := by
  decide +kernel
private theorem row18Source15 : (∑ i∈Finset.range 32,row18SourceSlice (480+i))=259722886118768 := by
  decide +kernel
private theorem row18Source16 : (∑ i∈Finset.range 32,row18SourceSlice (512+i))=256909505321328 := by
  decide +kernel
private theorem row18Source17 : (∑ i∈Finset.range 32,row18SourceSlice (544+i))=254091784598896 := by
  decide +kernel
private theorem row18Source18 : (∑ i∈Finset.range 32,row18SourceSlice (576+i))=251269723951472 := by
  decide +kernel
private theorem row18Source19 : (∑ i∈Finset.range 32,row18SourceSlice (608+i))=248443323379056 := by
  decide +kernel
private theorem row18Source20 : (∑ i∈Finset.range 32,row18SourceSlice (640+i))=245612582881648 := by
  decide +kernel
private theorem row18Source21 : (∑ i∈Finset.range 32,row18SourceSlice (672+i))=242777502459248 := by
  decide +kernel
private theorem row18Source22 : (∑ i∈Finset.range 32,row18SourceSlice (704+i))=239938082111856 := by
  decide +kernel
private theorem row18Source23 : (∑ i∈Finset.range 32,row18SourceSlice (736+i))=237094321839472 := by
  decide +kernel
private theorem row18Source24 : (∑ i∈Finset.range 32,row18SourceSlice (768+i))=234247270199628 := by
  decide +kernel
private theorem row18Source25 : (∑ i∈Finset.range 23,row18SourceSlice (800+i))=163005176405441 := by
  decide +kernel

private theorem row18Source_count : fastShearCount 1048575 6381083133 822 5110 264888=6863609997746573 := by
  have p0 : (∑ i∈Finset.range 32,row18SourceSlice i)=301402807081328 := by simpa only [Nat.zero_add] using row18Source0
  have p1 : (∑ i∈Finset.range 64,row18SourceSlice i)=600057332240096 := join row18SourceSlice 32 32 301402807081328 298654525158768 p0 row18Source1
  have p2 : (∑ i∈Finset.range 96,row18SourceSlice i)=895959235551312 := join row18SourceSlice 64 32 600057332240096 295901903311216 p1 row18Source2
  have p3 : (∑ i∈Finset.range 128,row18SourceSlice i)=1189104177089984 := join row18SourceSlice 96 32 895959235551312 293144941538672 p2 row18Source3
  have p4 : (∑ i∈Finset.range 160,row18SourceSlice i)=1479487816931120 := join row18SourceSlice 128 32 1189104177089984 290383639841136 p3 row18Source4
  have p5 : (∑ i∈Finset.range 192,row18SourceSlice i)=1767105815149728 := join row18SourceSlice 160 32 1479487816931120 287617998218608 p4 row18Source5
  have p6 : (∑ i∈Finset.range 224,row18SourceSlice i)=2051953831820816 := join row18SourceSlice 192 32 1767105815149728 284848016671088 p5 row18Source6
  have p7 : (∑ i∈Finset.range 256,row18SourceSlice i)=2334027527019392 := join row18SourceSlice 224 32 2051953831820816 282073695198576 p6 row18Source7
  have p8 : (∑ i∈Finset.range 288,row18SourceSlice i)=2613322560820464 := join row18SourceSlice 256 32 2334027527019392 279295033801072 p7 row18Source8
  have p9 : (∑ i∈Finset.range 320,row18SourceSlice i)=2889834593299040 := join row18SourceSlice 288 32 2613322560820464 276512032478576 p8 row18Source9
  have p10 : (∑ i∈Finset.range 352,row18SourceSlice i)=3163559284530128 := join row18SourceSlice 320 32 2889834593299040 273724691231088 p9 row18Source10
  have p11 : (∑ i∈Finset.range 384,row18SourceSlice i)=3434492294588736 := join row18SourceSlice 352 32 3163559284530128 270933010058608 p10 row18Source11
  have p12 : (∑ i∈Finset.range 416,row18SourceSlice i)=3702629283549872 := join row18SourceSlice 384 32 3434492294588736 268136988961136 p11 row18Source12
  have p13 : (∑ i∈Finset.range 448,row18SourceSlice i)=3967965911488544 := join row18SourceSlice 416 32 3702629283549872 265336627938672 p12 row18Source13
  have p14 : (∑ i∈Finset.range 480,row18SourceSlice i)=4230497838479760 := join row18SourceSlice 448 32 3967965911488544 262531926991216 p13 row18Source14
  have p15 : (∑ i∈Finset.range 512,row18SourceSlice i)=4490220724598528 := join row18SourceSlice 480 32 4230497838479760 259722886118768 p14 row18Source15
  have p16 : (∑ i∈Finset.range 544,row18SourceSlice i)=4747130229919856 := join row18SourceSlice 512 32 4490220724598528 256909505321328 p15 row18Source16
  have p17 : (∑ i∈Finset.range 576,row18SourceSlice i)=5001222014518752 := join row18SourceSlice 544 32 4747130229919856 254091784598896 p16 row18Source17
  have p18 : (∑ i∈Finset.range 608,row18SourceSlice i)=5252491738470224 := join row18SourceSlice 576 32 5001222014518752 251269723951472 p17 row18Source18
  have p19 : (∑ i∈Finset.range 640,row18SourceSlice i)=5500935061849280 := join row18SourceSlice 608 32 5252491738470224 248443323379056 p18 row18Source19
  have p20 : (∑ i∈Finset.range 672,row18SourceSlice i)=5746547644730928 := join row18SourceSlice 640 32 5500935061849280 245612582881648 p19 row18Source20
  have p21 : (∑ i∈Finset.range 704,row18SourceSlice i)=5989325147190176 := join row18SourceSlice 672 32 5746547644730928 242777502459248 p20 row18Source21
  have p22 : (∑ i∈Finset.range 736,row18SourceSlice i)=6229263229302032 := join row18SourceSlice 704 32 5989325147190176 239938082111856 p21 row18Source22
  have p23 : (∑ i∈Finset.range 768,row18SourceSlice i)=6466357551141504 := join row18SourceSlice 736 32 6229263229302032 237094321839472 p22 row18Source23
  have p24 : (∑ i∈Finset.range 800,row18SourceSlice i)=6700604821341132 := join row18SourceSlice 768 32 6466357551141504 234247270199628 p23 row18Source24
  have p25 : (∑ i∈Finset.range 823,row18SourceSlice i)=6863609997746573 := join row18SourceSlice 800 23 6700604821341132 163005176405441 p24 row18Source25
  exact p25

private def row18CofactorSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityShear 1048575 6375573133 821 5106 264888 k r

private theorem row18Cofactor0 : (∑ i∈Finset.range 32,row18CofactorSlice (0+i))=300888050130928 := by
  decide +kernel
private theorem row18Cofactor1 : (∑ i∈Finset.range 32,row18CofactorSlice (32+i))=298141915687920 := by
  decide +kernel
private theorem row18Cofactor2 : (∑ i∈Finset.range 32,row18CofactorSlice (64+i))=295391441319920 := by
  decide +kernel
private theorem row18Cofactor3 : (∑ i∈Finset.range 32,row18CofactorSlice (96+i))=292636627026928 := by
  decide +kernel
private theorem row18Cofactor4 : (∑ i∈Finset.range 32,row18CofactorSlice (128+i))=289877472808944 := by
  decide +kernel
private theorem row18Cofactor5 : (∑ i∈Finset.range 32,row18CofactorSlice (160+i))=287113978665968 := by
  decide +kernel
private theorem row18Cofactor6 : (∑ i∈Finset.range 32,row18CofactorSlice (192+i))=284346144598000 := by
  decide +kernel
private theorem row18Cofactor7 : (∑ i∈Finset.range 32,row18CofactorSlice (224+i))=281573970605040 := by
  decide +kernel
private theorem row18Cofactor8 : (∑ i∈Finset.range 32,row18CofactorSlice (256+i))=278797456687088 := by
  decide +kernel
private theorem row18Cofactor9 : (∑ i∈Finset.range 32,row18CofactorSlice (288+i))=276016602844144 := by
  decide +kernel
private theorem row18Cofactor10 : (∑ i∈Finset.range 32,row18CofactorSlice (320+i))=273231409076208 := by
  decide +kernel
private theorem row18Cofactor11 : (∑ i∈Finset.range 32,row18CofactorSlice (352+i))=270441875383280 := by
  decide +kernel
private theorem row18Cofactor12 : (∑ i∈Finset.range 32,row18CofactorSlice (384+i))=267648001765360 := by
  decide +kernel
private theorem row18Cofactor13 : (∑ i∈Finset.range 32,row18CofactorSlice (416+i))=264849788222448 := by
  decide +kernel
private theorem row18Cofactor14 : (∑ i∈Finset.range 32,row18CofactorSlice (448+i))=262047234754544 := by
  decide +kernel
private theorem row18Cofactor15 : (∑ i∈Finset.range 32,row18CofactorSlice (480+i))=259240341361648 := by
  decide +kernel
private theorem row18Cofactor16 : (∑ i∈Finset.range 32,row18CofactorSlice (512+i))=256429108043760 := by
  decide +kernel
private theorem row18Cofactor17 : (∑ i∈Finset.range 32,row18CofactorSlice (544+i))=253613534800880 := by
  decide +kernel
private theorem row18Cofactor18 : (∑ i∈Finset.range 32,row18CofactorSlice (576+i))=250793621633008 := by
  decide +kernel
private theorem row18Cofactor19 : (∑ i∈Finset.range 32,row18CofactorSlice (608+i))=247969368540144 := by
  decide +kernel
private theorem row18Cofactor20 : (∑ i∈Finset.range 32,row18CofactorSlice (640+i))=245140775522288 := by
  decide +kernel
private theorem row18Cofactor21 : (∑ i∈Finset.range 32,row18CofactorSlice (672+i))=242307842579440 := by
  decide +kernel
private theorem row18Cofactor22 : (∑ i∈Finset.range 32,row18CofactorSlice (704+i))=239470569711600 := by
  decide +kernel
private theorem row18Cofactor23 : (∑ i∈Finset.range 32,row18CofactorSlice (736+i))=236628956918768 := by
  decide +kernel
private theorem row18Cofactor24 : (∑ i∈Finset.range 32,row18CofactorSlice (768+i))=233784208288477 := by
  decide +kernel
private theorem row18Cofactor25 : (∑ i∈Finset.range 22,row18CofactorSlice (800+i))=155480670847273 := by
  decide +kernel

private theorem row18Cofactor_count : fastShearCount 1048575 6375573133 821 5106 264888=6843860967824006 := by
  have p0 : (∑ i∈Finset.range 32,row18CofactorSlice i)=300888050130928 := by simpa only [Nat.zero_add] using row18Cofactor0
  have p1 : (∑ i∈Finset.range 64,row18CofactorSlice i)=599029965818848 := join row18CofactorSlice 32 32 300888050130928 298141915687920 p0 row18Cofactor1
  have p2 : (∑ i∈Finset.range 96,row18CofactorSlice i)=894421407138768 := join row18CofactorSlice 64 32 599029965818848 295391441319920 p1 row18Cofactor2
  have p3 : (∑ i∈Finset.range 128,row18CofactorSlice i)=1187058034165696 := join row18CofactorSlice 96 32 894421407138768 292636627026928 p2 row18Cofactor3
  have p4 : (∑ i∈Finset.range 160,row18CofactorSlice i)=1476935506974640 := join row18CofactorSlice 128 32 1187058034165696 289877472808944 p3 row18Cofactor4
  have p5 : (∑ i∈Finset.range 192,row18CofactorSlice i)=1764049485640608 := join row18CofactorSlice 160 32 1476935506974640 287113978665968 p4 row18Cofactor5
  have p6 : (∑ i∈Finset.range 224,row18CofactorSlice i)=2048395630238608 := join row18CofactorSlice 192 32 1764049485640608 284346144598000 p5 row18Cofactor6
  have p7 : (∑ i∈Finset.range 256,row18CofactorSlice i)=2329969600843648 := join row18CofactorSlice 224 32 2048395630238608 281573970605040 p6 row18Cofactor7
  have p8 : (∑ i∈Finset.range 288,row18CofactorSlice i)=2608767057530736 := join row18CofactorSlice 256 32 2329969600843648 278797456687088 p7 row18Cofactor8
  have p9 : (∑ i∈Finset.range 320,row18CofactorSlice i)=2884783660374880 := join row18CofactorSlice 288 32 2608767057530736 276016602844144 p8 row18Cofactor9
  have p10 : (∑ i∈Finset.range 352,row18CofactorSlice i)=3158015069451088 := join row18CofactorSlice 320 32 2884783660374880 273231409076208 p9 row18Cofactor10
  have p11 : (∑ i∈Finset.range 384,row18CofactorSlice i)=3428456944834368 := join row18CofactorSlice 352 32 3158015069451088 270441875383280 p10 row18Cofactor11
  have p12 : (∑ i∈Finset.range 416,row18CofactorSlice i)=3696104946599728 := join row18CofactorSlice 384 32 3428456944834368 267648001765360 p11 row18Cofactor12
  have p13 : (∑ i∈Finset.range 448,row18CofactorSlice i)=3960954734822176 := join row18CofactorSlice 416 32 3696104946599728 264849788222448 p12 row18Cofactor13
  have p14 : (∑ i∈Finset.range 480,row18CofactorSlice i)=4223001969576720 := join row18CofactorSlice 448 32 3960954734822176 262047234754544 p13 row18Cofactor14
  have p15 : (∑ i∈Finset.range 512,row18CofactorSlice i)=4482242310938368 := join row18CofactorSlice 480 32 4223001969576720 259240341361648 p14 row18Cofactor15
  have p16 : (∑ i∈Finset.range 544,row18CofactorSlice i)=4738671418982128 := join row18CofactorSlice 512 32 4482242310938368 256429108043760 p15 row18Cofactor16
  have p17 : (∑ i∈Finset.range 576,row18CofactorSlice i)=4992284953783008 := join row18CofactorSlice 544 32 4738671418982128 253613534800880 p16 row18Cofactor17
  have p18 : (∑ i∈Finset.range 608,row18CofactorSlice i)=5243078575416016 := join row18CofactorSlice 576 32 4992284953783008 250793621633008 p17 row18Cofactor18
  have p19 : (∑ i∈Finset.range 640,row18CofactorSlice i)=5491047943956160 := join row18CofactorSlice 608 32 5243078575416016 247969368540144 p18 row18Cofactor19
  have p20 : (∑ i∈Finset.range 672,row18CofactorSlice i)=5736188719478448 := join row18CofactorSlice 640 32 5491047943956160 245140775522288 p19 row18Cofactor20
  have p21 : (∑ i∈Finset.range 704,row18CofactorSlice i)=5978496562057888 := join row18CofactorSlice 672 32 5736188719478448 242307842579440 p20 row18Cofactor21
  have p22 : (∑ i∈Finset.range 736,row18CofactorSlice i)=6217967131769488 := join row18CofactorSlice 704 32 5978496562057888 239470569711600 p21 row18Cofactor22
  have p23 : (∑ i∈Finset.range 768,row18CofactorSlice i)=6454596088688256 := join row18CofactorSlice 736 32 6217967131769488 236628956918768 p22 row18Cofactor23
  have p24 : (∑ i∈Finset.range 800,row18CofactorSlice i)=6688380296976733 := join row18CofactorSlice 768 32 6454596088688256 233784208288477 p23 row18Cofactor24
  have p25 : (∑ i∈Finset.range 822,row18CofactorSlice i)=6843860967824006 := join row18CofactorSlice 800 22 6688380296976733 155480670847273 p24 row18Cofactor25
  exact p25

private def plan18 : ExteriorPlan := ⟨2000,822,264,10,265,5110⟩

private theorem row18_endpoint : plan18.numeric 1048575 5510000 1482269 2097152 248271 8849 264888 := by
  unfold ExteriorPlan.numeric
  dsimp only
  rw [show plan18.weight 1482269 2097152 248271 8849=6381083133 by decide,
    show 6381083133-5510000=6375573133 by decide,
    show plan18.s=822 by rfl, show plan18.J=5110 by rfl,
    show 822-1=821 by decide, show 5110-4=5106 by decide]
  rw [fastShearCount_eq _ _ _ _ _ (by decide),fastShearCount_eq _ _ _ _ _ (by decide),
    row18Source_count,row18Cofactor_count]
  simp only [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private def row19SourceSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityShear 1048575 6428639541 851 5134 265634 k r

private theorem row19Source0 : (∑ i∈Finset.range 32,row19SourceSlice (0+i))=305691545370720 := by
  decide +kernel
private theorem row19Source1 : (∑ i∈Finset.range 32,row19SourceSlice (32+i))=302930366348384 := by
  decide +kernel
private theorem row19Source2 : (∑ i∈Finset.range 32,row19SourceSlice (64+i))=300164835178592 := by
  decide +kernel
private theorem row19Source3 : (∑ i∈Finset.range 32,row19SourceSlice (96+i))=297394951861344 := by
  decide +kernel
private theorem row19Source4 : (∑ i∈Finset.range 32,row19SourceSlice (128+i))=294620716396640 := by
  decide +kernel
private theorem row19Source5 : (∑ i∈Finset.range 32,row19SourceSlice (160+i))=291842128784480 := by
  decide +kernel
private theorem row19Source6 : (∑ i∈Finset.range 32,row19SourceSlice (192+i))=289059189024864 := by
  decide +kernel
private theorem row19Source7 : (∑ i∈Finset.range 32,row19SourceSlice (224+i))=286271897117792 := by
  decide +kernel
private theorem row19Source8 : (∑ i∈Finset.range 32,row19SourceSlice (256+i))=283480253063264 := by
  decide +kernel
private theorem row19Source9 : (∑ i∈Finset.range 32,row19SourceSlice (288+i))=280684256861280 := by
  decide +kernel
private theorem row19Source10 : (∑ i∈Finset.range 32,row19SourceSlice (320+i))=277883908511840 := by
  decide +kernel
private theorem row19Source11 : (∑ i∈Finset.range 32,row19SourceSlice (352+i))=275079208014944 := by
  decide +kernel
private theorem row19Source12 : (∑ i∈Finset.range 32,row19SourceSlice (384+i))=272270155370592 := by
  decide +kernel
private theorem row19Source13 : (∑ i∈Finset.range 32,row19SourceSlice (416+i))=269456750578784 := by
  decide +kernel
private theorem row19Source14 : (∑ i∈Finset.range 32,row19SourceSlice (448+i))=266638993639520 := by
  decide +kernel
private theorem row19Source15 : (∑ i∈Finset.range 32,row19SourceSlice (480+i))=263816884552800 := by
  decide +kernel
private theorem row19Source16 : (∑ i∈Finset.range 32,row19SourceSlice (512+i))=260990423318624 := by
  decide +kernel
private theorem row19Source17 : (∑ i∈Finset.range 32,row19SourceSlice (544+i))=258159609936992 := by
  decide +kernel
private theorem row19Source18 : (∑ i∈Finset.range 32,row19SourceSlice (576+i))=255324444407904 := by
  decide +kernel
private theorem row19Source19 : (∑ i∈Finset.range 32,row19SourceSlice (608+i))=252484926731360 := by
  decide +kernel
private theorem row19Source20 : (∑ i∈Finset.range 32,row19SourceSlice (640+i))=249641056907360 := by
  decide +kernel
private theorem row19Source21 : (∑ i∈Finset.range 32,row19SourceSlice (672+i))=246792834935904 := by
  decide +kernel
private theorem row19Source22 : (∑ i∈Finset.range 32,row19SourceSlice (704+i))=243940260816992 := by
  decide +kernel
private theorem row19Source23 : (∑ i∈Finset.range 32,row19SourceSlice (736+i))=241083334550624 := by
  decide +kernel
private theorem row19Source24 : (∑ i∈Finset.range 32,row19SourceSlice (768+i))=238222066978213 := by
  decide +kernel
private theorem row19Source25 : (∑ i∈Finset.range 32,row19SourceSlice (800+i))=235361804835448 := by
  decide +kernel
private theorem row19Source26 : (∑ i∈Finset.range 20,row19SourceSlice (832+i))=142027626964699 := by
  decide +kernel

private theorem row19Source_count : fastShearCount 1048575 6428639541 851 5134 265634=7181314431059960 := by
  have p0 : (∑ i∈Finset.range 32,row19SourceSlice i)=305691545370720 := by simpa only [Nat.zero_add] using row19Source0
  have p1 : (∑ i∈Finset.range 64,row19SourceSlice i)=608621911719104 := join row19SourceSlice 32 32 305691545370720 302930366348384 p0 row19Source1
  have p2 : (∑ i∈Finset.range 96,row19SourceSlice i)=908786746897696 := join row19SourceSlice 64 32 608621911719104 300164835178592 p1 row19Source2
  have p3 : (∑ i∈Finset.range 128,row19SourceSlice i)=1206181698759040 := join row19SourceSlice 96 32 908786746897696 297394951861344 p2 row19Source3
  have p4 : (∑ i∈Finset.range 160,row19SourceSlice i)=1500802415155680 := join row19SourceSlice 128 32 1206181698759040 294620716396640 p3 row19Source4
  have p5 : (∑ i∈Finset.range 192,row19SourceSlice i)=1792644543940160 := join row19SourceSlice 160 32 1500802415155680 291842128784480 p4 row19Source5
  have p6 : (∑ i∈Finset.range 224,row19SourceSlice i)=2081703732965024 := join row19SourceSlice 192 32 1792644543940160 289059189024864 p5 row19Source6
  have p7 : (∑ i∈Finset.range 256,row19SourceSlice i)=2367975630082816 := join row19SourceSlice 224 32 2081703732965024 286271897117792 p6 row19Source7
  have p8 : (∑ i∈Finset.range 288,row19SourceSlice i)=2651455883146080 := join row19SourceSlice 256 32 2367975630082816 283480253063264 p7 row19Source8
  have p9 : (∑ i∈Finset.range 320,row19SourceSlice i)=2932140140007360 := join row19SourceSlice 288 32 2651455883146080 280684256861280 p8 row19Source9
  have p10 : (∑ i∈Finset.range 352,row19SourceSlice i)=3210024048519200 := join row19SourceSlice 320 32 2932140140007360 277883908511840 p9 row19Source10
  have p11 : (∑ i∈Finset.range 384,row19SourceSlice i)=3485103256534144 := join row19SourceSlice 352 32 3210024048519200 275079208014944 p10 row19Source11
  have p12 : (∑ i∈Finset.range 416,row19SourceSlice i)=3757373411904736 := join row19SourceSlice 384 32 3485103256534144 272270155370592 p11 row19Source12
  have p13 : (∑ i∈Finset.range 448,row19SourceSlice i)=4026830162483520 := join row19SourceSlice 416 32 3757373411904736 269456750578784 p12 row19Source13
  have p14 : (∑ i∈Finset.range 480,row19SourceSlice i)=4293469156123040 := join row19SourceSlice 448 32 4026830162483520 266638993639520 p13 row19Source14
  have p15 : (∑ i∈Finset.range 512,row19SourceSlice i)=4557286040675840 := join row19SourceSlice 480 32 4293469156123040 263816884552800 p14 row19Source15
  have p16 : (∑ i∈Finset.range 544,row19SourceSlice i)=4818276463994464 := join row19SourceSlice 512 32 4557286040675840 260990423318624 p15 row19Source16
  have p17 : (∑ i∈Finset.range 576,row19SourceSlice i)=5076436073931456 := join row19SourceSlice 544 32 4818276463994464 258159609936992 p16 row19Source17
  have p18 : (∑ i∈Finset.range 608,row19SourceSlice i)=5331760518339360 := join row19SourceSlice 576 32 5076436073931456 255324444407904 p17 row19Source18
  have p19 : (∑ i∈Finset.range 640,row19SourceSlice i)=5584245445070720 := join row19SourceSlice 608 32 5331760518339360 252484926731360 p18 row19Source19
  have p20 : (∑ i∈Finset.range 672,row19SourceSlice i)=5833886501978080 := join row19SourceSlice 640 32 5584245445070720 249641056907360 p19 row19Source20
  have p21 : (∑ i∈Finset.range 704,row19SourceSlice i)=6080679336913984 := join row19SourceSlice 672 32 5833886501978080 246792834935904 p20 row19Source21
  have p22 : (∑ i∈Finset.range 736,row19SourceSlice i)=6324619597730976 := join row19SourceSlice 704 32 6080679336913984 243940260816992 p21 row19Source22
  have p23 : (∑ i∈Finset.range 768,row19SourceSlice i)=6565702932281600 := join row19SourceSlice 736 32 6324619597730976 241083334550624 p22 row19Source23
  have p24 : (∑ i∈Finset.range 800,row19SourceSlice i)=6803924999259813 := join row19SourceSlice 768 32 6565702932281600 238222066978213 p23 row19Source24
  have p25 : (∑ i∈Finset.range 832,row19SourceSlice i)=7039286804095261 := join row19SourceSlice 800 32 6803924999259813 235361804835448 p24 row19Source25
  have p26 : (∑ i∈Finset.range 852,row19SourceSlice i)=7181314431059960 := join row19SourceSlice 832 20 7039286804095261 142027626964699 p25 row19Source26
  exact p26

private def row19CofactorSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityShear 1048575 6423129541 850 5130 265634 k r

private theorem row19Cofactor0 : (∑ i∈Finset.range 32,row19CofactorSlice (0+i))=305173239581408 := by
  decide +kernel
private theorem row19Cofactor1 : (∑ i∈Finset.range 32,row19CofactorSlice (32+i))=302414208038624 := by
  decide +kernel
private theorem row19Cofactor2 : (∑ i∈Finset.range 32,row19CofactorSlice (64+i))=299650824348384 := by
  decide +kernel
private theorem row19Cofactor3 : (∑ i∈Finset.range 32,row19CofactorSlice (96+i))=296883088510688 := by
  decide +kernel
private theorem row19Cofactor4 : (∑ i∈Finset.range 32,row19CofactorSlice (128+i))=294111000525536 := by
  decide +kernel
private theorem row19Cofactor5 : (∑ i∈Finset.range 32,row19CofactorSlice (160+i))=291334560392928 := by
  decide +kernel
private theorem row19Cofactor6 : (∑ i∈Finset.range 32,row19CofactorSlice (192+i))=288553768112864 := by
  decide +kernel
private theorem row19Cofactor7 : (∑ i∈Finset.range 32,row19CofactorSlice (224+i))=285768623685344 := by
  decide +kernel
private theorem row19Cofactor8 : (∑ i∈Finset.range 32,row19CofactorSlice (256+i))=282979127110368 := by
  decide +kernel
private theorem row19Cofactor9 : (∑ i∈Finset.range 32,row19CofactorSlice (288+i))=280185278387936 := by
  decide +kernel
private theorem row19Cofactor10 : (∑ i∈Finset.range 32,row19CofactorSlice (320+i))=277387077518048 := by
  decide +kernel
private theorem row19Cofactor11 : (∑ i∈Finset.range 32,row19CofactorSlice (352+i))=274584524500704 := by
  decide +kernel
private theorem row19Cofactor12 : (∑ i∈Finset.range 32,row19CofactorSlice (384+i))=271777619335904 := by
  decide +kernel
private theorem row19Cofactor13 : (∑ i∈Finset.range 32,row19CofactorSlice (416+i))=268966362023648 := by
  decide +kernel
private theorem row19Cofactor14 : (∑ i∈Finset.range 32,row19CofactorSlice (448+i))=266150752563936 := by
  decide +kernel
private theorem row19Cofactor15 : (∑ i∈Finset.range 32,row19CofactorSlice (480+i))=263330790956768 := by
  decide +kernel
private theorem row19Cofactor16 : (∑ i∈Finset.range 32,row19CofactorSlice (512+i))=260506477202144 := by
  decide +kernel
private theorem row19Cofactor17 : (∑ i∈Finset.range 32,row19CofactorSlice (544+i))=257677811300064 := by
  decide +kernel
private theorem row19Cofactor18 : (∑ i∈Finset.range 32,row19CofactorSlice (576+i))=254844793250528 := by
  decide +kernel
private theorem row19Cofactor19 : (∑ i∈Finset.range 32,row19CofactorSlice (608+i))=252007423053536 := by
  decide +kernel
private theorem row19Cofactor20 : (∑ i∈Finset.range 32,row19CofactorSlice (640+i))=249165700709088 := by
  decide +kernel
private theorem row19Cofactor21 : (∑ i∈Finset.range 32,row19CofactorSlice (672+i))=246319626217184 := by
  decide +kernel
private theorem row19Cofactor22 : (∑ i∈Finset.range 32,row19CofactorSlice (704+i))=243469199577824 := by
  decide +kernel
private theorem row19Cofactor23 : (∑ i∈Finset.range 32,row19CofactorSlice (736+i))=240614420791008 := by
  decide +kernel
private theorem row19Cofactor24 : (∑ i∈Finset.range 32,row19CofactorSlice (768+i))=237755309415563 := by
  decide +kernel
private theorem row19Cofactor25 : (∑ i∈Finset.range 32,row19CofactorSlice (800+i))=234897631273288 := by
  decide +kernel
private theorem row19Cofactor26 : (∑ i∈Finset.range 19,row19CofactorSlice (832+i))=134502753943408 := by
  decide +kernel

private theorem row19Cofactor_count : fastShearCount 1048575 6423129541 850 5130 265634=7161011992326723 := by
  have p0 : (∑ i∈Finset.range 32,row19CofactorSlice i)=305173239581408 := by simpa only [Nat.zero_add] using row19Cofactor0
  have p1 : (∑ i∈Finset.range 64,row19CofactorSlice i)=607587447620032 := join row19CofactorSlice 32 32 305173239581408 302414208038624 p0 row19Cofactor1
  have p2 : (∑ i∈Finset.range 96,row19CofactorSlice i)=907238271968416 := join row19CofactorSlice 64 32 607587447620032 299650824348384 p1 row19Cofactor2
  have p3 : (∑ i∈Finset.range 128,row19CofactorSlice i)=1204121360479104 := join row19CofactorSlice 96 32 907238271968416 296883088510688 p2 row19Cofactor3
  have p4 : (∑ i∈Finset.range 160,row19CofactorSlice i)=1498232361004640 := join row19CofactorSlice 128 32 1204121360479104 294111000525536 p3 row19Cofactor4
  have p5 : (∑ i∈Finset.range 192,row19CofactorSlice i)=1789566921397568 := join row19CofactorSlice 160 32 1498232361004640 291334560392928 p4 row19Cofactor5
  have p6 : (∑ i∈Finset.range 224,row19CofactorSlice i)=2078120689510432 := join row19CofactorSlice 192 32 1789566921397568 288553768112864 p5 row19Cofactor6
  have p7 : (∑ i∈Finset.range 256,row19CofactorSlice i)=2363889313195776 := join row19CofactorSlice 224 32 2078120689510432 285768623685344 p6 row19Cofactor7
  have p8 : (∑ i∈Finset.range 288,row19CofactorSlice i)=2646868440306144 := join row19CofactorSlice 256 32 2363889313195776 282979127110368 p7 row19Cofactor8
  have p9 : (∑ i∈Finset.range 320,row19CofactorSlice i)=2927053718694080 := join row19CofactorSlice 288 32 2646868440306144 280185278387936 p8 row19Cofactor9
  have p10 : (∑ i∈Finset.range 352,row19CofactorSlice i)=3204440796212128 := join row19CofactorSlice 320 32 2927053718694080 277387077518048 p9 row19Cofactor10
  have p11 : (∑ i∈Finset.range 384,row19CofactorSlice i)=3479025320712832 := join row19CofactorSlice 352 32 3204440796212128 274584524500704 p10 row19Cofactor11
  have p12 : (∑ i∈Finset.range 416,row19CofactorSlice i)=3750802940048736 := join row19CofactorSlice 384 32 3479025320712832 271777619335904 p11 row19Cofactor12
  have p13 : (∑ i∈Finset.range 448,row19CofactorSlice i)=4019769302072384 := join row19CofactorSlice 416 32 3750802940048736 268966362023648 p12 row19Cofactor13
  have p14 : (∑ i∈Finset.range 480,row19CofactorSlice i)=4285920054636320 := join row19CofactorSlice 448 32 4019769302072384 266150752563936 p13 row19Cofactor14
  have p15 : (∑ i∈Finset.range 512,row19CofactorSlice i)=4549250845593088 := join row19CofactorSlice 480 32 4285920054636320 263330790956768 p14 row19Cofactor15
  have p16 : (∑ i∈Finset.range 544,row19CofactorSlice i)=4809757322795232 := join row19CofactorSlice 512 32 4549250845593088 260506477202144 p15 row19Cofactor16
  have p17 : (∑ i∈Finset.range 576,row19CofactorSlice i)=5067435134095296 := join row19CofactorSlice 544 32 4809757322795232 257677811300064 p16 row19Cofactor17
  have p18 : (∑ i∈Finset.range 608,row19CofactorSlice i)=5322279927345824 := join row19CofactorSlice 576 32 5067435134095296 254844793250528 p17 row19Cofactor18
  have p19 : (∑ i∈Finset.range 640,row19CofactorSlice i)=5574287350399360 := join row19CofactorSlice 608 32 5322279927345824 252007423053536 p18 row19Cofactor19
  have p20 : (∑ i∈Finset.range 672,row19CofactorSlice i)=5823453051108448 := join row19CofactorSlice 640 32 5574287350399360 249165700709088 p19 row19Cofactor20
  have p21 : (∑ i∈Finset.range 704,row19CofactorSlice i)=6069772677325632 := join row19CofactorSlice 672 32 5823453051108448 246319626217184 p20 row19Cofactor21
  have p22 : (∑ i∈Finset.range 736,row19CofactorSlice i)=6313241876903456 := join row19CofactorSlice 704 32 6069772677325632 243469199577824 p21 row19Cofactor22
  have p23 : (∑ i∈Finset.range 768,row19CofactorSlice i)=6553856297694464 := join row19CofactorSlice 736 32 6313241876903456 240614420791008 p22 row19Cofactor23
  have p24 : (∑ i∈Finset.range 800,row19CofactorSlice i)=6791611607110027 := join row19CofactorSlice 768 32 6553856297694464 237755309415563 p23 row19Cofactor24
  have p25 : (∑ i∈Finset.range 832,row19CofactorSlice i)=7026509238383315 := join row19CofactorSlice 800 32 6791611607110027 234897631273288 p24 row19Cofactor25
  have p26 : (∑ i∈Finset.range 851,row19CofactorSlice i)=7161011992326723 := join row19CofactorSlice 832 19 7026509238383315 134502753943408 p25 row19Cofactor26
  exact p26

private def plan19 : ExteriorPlan := ⟨2000,851,259,103,372,5134⟩

private theorem row19_endpoint : plan19.numeric 1048575 5510000 1482269 2097152 249392 8871 265634 := by
  unfold ExteriorPlan.numeric
  dsimp only
  rw [show plan19.weight 1482269 2097152 249392 8871=6428639541 by decide,
    show 6428639541-5510000=6423129541 by decide,
    show plan19.s=851 by rfl, show plan19.J=5134 by rfl,
    show 851-1=850 by decide, show 5134-4=5130 by decide]
  rw [fastShearCount_eq _ _ _ _ _ (by decide),fastShearCount_eq _ _ _ _ _ (by decide),
    row19Source_count,row19Cofactor_count]
  simp only [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel

private def row20SourceSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityShear 1048575 6168575511 1038 5879 267126 k r

private theorem row20Source0 : (∑ i∈Finset.range 32,row20SourceSlice (0+i))=288830955578219 := by
  decide +kernel
private theorem row20Source1 : (∑ i∈Finset.range 32,row20SourceSlice (32+i))=285689293677416 := by
  decide +kernel
private theorem row20Source2 : (∑ i∈Finset.range 32,row20SourceSlice (64+i))=282564808797288 := by
  decide +kernel
private theorem row20Source3 : (∑ i∈Finset.range 32,row20SourceSlice (96+i))=279457503737192 := by
  decide +kernel
private theorem row20Source4 : (∑ i∈Finset.range 32,row20SourceSlice (128+i))=276367378497128 := by
  decide +kernel
private theorem row20Source5 : (∑ i∈Finset.range 32,row20SourceSlice (160+i))=273294433077096 := by
  decide +kernel
private theorem row20Source6 : (∑ i∈Finset.range 32,row20SourceSlice (192+i))=270238667477096 := by
  decide +kernel
private theorem row20Source7 : (∑ i∈Finset.range 32,row20SourceSlice (224+i))=267200081697128 := by
  decide +kernel
private theorem row20Source8 : (∑ i∈Finset.range 32,row20SourceSlice (256+i))=264178675737192 := by
  decide +kernel
private theorem row20Source9 : (∑ i∈Finset.range 32,row20SourceSlice (288+i))=261174449597288 := by
  decide +kernel
private theorem row20Source10 : (∑ i∈Finset.range 32,row20SourceSlice (320+i))=258187403277416 := by
  decide +kernel
private theorem row20Source11 : (∑ i∈Finset.range 32,row20SourceSlice (352+i))=255217536777576 := by
  decide +kernel
private theorem row20Source12 : (∑ i∈Finset.range 32,row20SourceSlice (384+i))=252264850097768 := by
  decide +kernel
private theorem row20Source13 : (∑ i∈Finset.range 32,row20SourceSlice (416+i))=249329343237992 := by
  decide +kernel
private theorem row20Source14 : (∑ i∈Finset.range 32,row20SourceSlice (448+i))=246411016198248 := by
  decide +kernel
private theorem row20Source15 : (∑ i∈Finset.range 32,row20SourceSlice (480+i))=243509868978536 := by
  decide +kernel
private theorem row20Source16 : (∑ i∈Finset.range 32,row20SourceSlice (512+i))=240625901578856 := by
  decide +kernel
private theorem row20Source17 : (∑ i∈Finset.range 32,row20SourceSlice (544+i))=237759113999208 := by
  decide +kernel
private theorem row20Source18 : (∑ i∈Finset.range 32,row20SourceSlice (576+i))=234909506239592 := by
  decide +kernel
private theorem row20Source19 : (∑ i∈Finset.range 32,row20SourceSlice (608+i))=232077078300008 := by
  decide +kernel
private theorem row20Source20 : (∑ i∈Finset.range 32,row20SourceSlice (640+i))=229261830180456 := by
  decide +kernel
private theorem row20Source21 : (∑ i∈Finset.range 32,row20SourceSlice (672+i))=226463761880936 := by
  decide +kernel
private theorem row20Source22 : (∑ i∈Finset.range 32,row20SourceSlice (704+i))=223682873401448 := by
  decide +kernel
private theorem row20Source23 : (∑ i∈Finset.range 32,row20SourceSlice (736+i))=220919164741992 := by
  decide +kernel
private theorem row20Source24 : (∑ i∈Finset.range 32,row20SourceSlice (768+i))=218172635902568 := by
  decide +kernel
private theorem row20Source25 : (∑ i∈Finset.range 32,row20SourceSlice (800+i))=215443286883176 := by
  decide +kernel
private theorem row20Source26 : (∑ i∈Finset.range 32,row20SourceSlice (832+i))=212731117683816 := by
  decide +kernel
private theorem row20Source27 : (∑ i∈Finset.range 32,row20SourceSlice (864+i))=210036128304488 := by
  decide +kernel
private theorem row20Source28 : (∑ i∈Finset.range 32,row20SourceSlice (896+i))=207358318745192 := by
  decide +kernel
private theorem row20Source29 : (∑ i∈Finset.range 32,row20SourceSlice (928+i))=204697689005928 := by
  decide +kernel
private theorem row20Source30 : (∑ i∈Finset.range 32,row20SourceSlice (960+i))=202054239086696 := by
  decide +kernel
private theorem row20Source31 : (∑ i∈Finset.range 32,row20SourceSlice (992+i))=199427968987496 := by
  decide +kernel
private theorem row20Source32 : (∑ i∈Finset.range 15,row20SourceSlice (1024+i))=89506110675643 := by
  decide +kernel

private theorem row20Source_count : fastShearCount 1048575 6168575511 1038 5879 267126=7859042992038078 := by
  have p0 : (∑ i∈Finset.range 32,row20SourceSlice i)=288830955578219 := by simpa only [Nat.zero_add] using row20Source0
  have p1 : (∑ i∈Finset.range 64,row20SourceSlice i)=574520249255635 := join row20SourceSlice 32 32 288830955578219 285689293677416 p0 row20Source1
  have p2 : (∑ i∈Finset.range 96,row20SourceSlice i)=857085058052923 := join row20SourceSlice 64 32 574520249255635 282564808797288 p1 row20Source2
  have p3 : (∑ i∈Finset.range 128,row20SourceSlice i)=1136542561790115 := join row20SourceSlice 96 32 857085058052923 279457503737192 p2 row20Source3
  have p4 : (∑ i∈Finset.range 160,row20SourceSlice i)=1412909940287243 := join row20SourceSlice 128 32 1136542561790115 276367378497128 p3 row20Source4
  have p5 : (∑ i∈Finset.range 192,row20SourceSlice i)=1686204373364339 := join row20SourceSlice 160 32 1412909940287243 273294433077096 p4 row20Source5
  have p6 : (∑ i∈Finset.range 224,row20SourceSlice i)=1956443040841435 := join row20SourceSlice 192 32 1686204373364339 270238667477096 p5 row20Source6
  have p7 : (∑ i∈Finset.range 256,row20SourceSlice i)=2223643122538563 := join row20SourceSlice 224 32 1956443040841435 267200081697128 p6 row20Source7
  have p8 : (∑ i∈Finset.range 288,row20SourceSlice i)=2487821798275755 := join row20SourceSlice 256 32 2223643122538563 264178675737192 p7 row20Source8
  have p9 : (∑ i∈Finset.range 320,row20SourceSlice i)=2748996247873043 := join row20SourceSlice 288 32 2487821798275755 261174449597288 p8 row20Source9
  have p10 : (∑ i∈Finset.range 352,row20SourceSlice i)=3007183651150459 := join row20SourceSlice 320 32 2748996247873043 258187403277416 p9 row20Source10
  have p11 : (∑ i∈Finset.range 384,row20SourceSlice i)=3262401187928035 := join row20SourceSlice 352 32 3007183651150459 255217536777576 p10 row20Source11
  have p12 : (∑ i∈Finset.range 416,row20SourceSlice i)=3514666038025803 := join row20SourceSlice 384 32 3262401187928035 252264850097768 p11 row20Source12
  have p13 : (∑ i∈Finset.range 448,row20SourceSlice i)=3763995381263795 := join row20SourceSlice 416 32 3514666038025803 249329343237992 p12 row20Source13
  have p14 : (∑ i∈Finset.range 480,row20SourceSlice i)=4010406397462043 := join row20SourceSlice 448 32 3763995381263795 246411016198248 p13 row20Source14
  have p15 : (∑ i∈Finset.range 512,row20SourceSlice i)=4253916266440579 := join row20SourceSlice 480 32 4010406397462043 243509868978536 p14 row20Source15
  have p16 : (∑ i∈Finset.range 544,row20SourceSlice i)=4494542168019435 := join row20SourceSlice 512 32 4253916266440579 240625901578856 p15 row20Source16
  have p17 : (∑ i∈Finset.range 576,row20SourceSlice i)=4732301282018643 := join row20SourceSlice 544 32 4494542168019435 237759113999208 p16 row20Source17
  have p18 : (∑ i∈Finset.range 608,row20SourceSlice i)=4967210788258235 := join row20SourceSlice 576 32 4732301282018643 234909506239592 p17 row20Source18
  have p19 : (∑ i∈Finset.range 640,row20SourceSlice i)=5199287866558243 := join row20SourceSlice 608 32 4967210788258235 232077078300008 p18 row20Source19
  have p20 : (∑ i∈Finset.range 672,row20SourceSlice i)=5428549696738699 := join row20SourceSlice 640 32 5199287866558243 229261830180456 p19 row20Source20
  have p21 : (∑ i∈Finset.range 704,row20SourceSlice i)=5655013458619635 := join row20SourceSlice 672 32 5428549696738699 226463761880936 p20 row20Source21
  have p22 : (∑ i∈Finset.range 736,row20SourceSlice i)=5878696332021083 := join row20SourceSlice 704 32 5655013458619635 223682873401448 p21 row20Source22
  have p23 : (∑ i∈Finset.range 768,row20SourceSlice i)=6099615496763075 := join row20SourceSlice 736 32 5878696332021083 220919164741992 p22 row20Source23
  have p24 : (∑ i∈Finset.range 800,row20SourceSlice i)=6317788132665643 := join row20SourceSlice 768 32 6099615496763075 218172635902568 p23 row20Source24
  have p25 : (∑ i∈Finset.range 832,row20SourceSlice i)=6533231419548819 := join row20SourceSlice 800 32 6317788132665643 215443286883176 p24 row20Source25
  have p26 : (∑ i∈Finset.range 864,row20SourceSlice i)=6745962537232635 := join row20SourceSlice 832 32 6533231419548819 212731117683816 p25 row20Source26
  have p27 : (∑ i∈Finset.range 896,row20SourceSlice i)=6955998665537123 := join row20SourceSlice 864 32 6745962537232635 210036128304488 p26 row20Source27
  have p28 : (∑ i∈Finset.range 928,row20SourceSlice i)=7163356984282315 := join row20SourceSlice 896 32 6955998665537123 207358318745192 p27 row20Source28
  have p29 : (∑ i∈Finset.range 960,row20SourceSlice i)=7368054673288243 := join row20SourceSlice 928 32 7163356984282315 204697689005928 p28 row20Source29
  have p30 : (∑ i∈Finset.range 992,row20SourceSlice i)=7570108912374939 := join row20SourceSlice 960 32 7368054673288243 202054239086696 p29 row20Source30
  have p31 : (∑ i∈Finset.range 1024,row20SourceSlice i)=7769536881362435 := join row20SourceSlice 992 32 7570108912374939 199427968987496 p30 row20Source31
  have p32 : (∑ i∈Finset.range 1039,row20SourceSlice i)=7859042992038078 := join row20SourceSlice 1024 15 7769536881362435 89506110675643 p31 row20Source32
  exact p32

private def row20CofactorSlice (k : ℕ) : ℕ :=
  ∑ r∈Finset.range 2,fastParityShear 1048575 6163065511 1037 5875 267126 k r

private theorem row20Cofactor0 : (∑ i∈Finset.range 32,row20CofactorSlice (0+i))=288313896095555 := by
  decide +kernel
private theorem row20Cofactor1 : (∑ i∈Finset.range 32,row20CofactorSlice (32+i))=285175053254664 := by
  decide +kernel
private theorem row20Cofactor2 : (∑ i∈Finset.range 32,row20CofactorSlice (64+i))=282053389491976 := by
  decide +kernel
private theorem row20Cofactor3 : (∑ i∈Finset.range 32,row20CofactorSlice (96+i))=278948905549320 := by
  decide +kernel
private theorem row20Cofactor4 : (∑ i∈Finset.range 32,row20CofactorSlice (128+i))=275861601426696 := by
  decide +kernel
private theorem row20Cofactor5 : (∑ i∈Finset.range 32,row20CofactorSlice (160+i))=272791477124104 := by
  decide +kernel
private theorem row20Cofactor6 : (∑ i∈Finset.range 32,row20CofactorSlice (192+i))=269738532641544 := by
  decide +kernel
private theorem row20Cofactor7 : (∑ i∈Finset.range 32,row20CofactorSlice (224+i))=266702767979016 := by
  decide +kernel
private theorem row20Cofactor8 : (∑ i∈Finset.range 32,row20CofactorSlice (256+i))=263684183136520 := by
  decide +kernel
private theorem row20Cofactor9 : (∑ i∈Finset.range 32,row20CofactorSlice (288+i))=260682778114056 := by
  decide +kernel
private theorem row20Cofactor10 : (∑ i∈Finset.range 32,row20CofactorSlice (320+i))=257698552911624 := by
  decide +kernel
private theorem row20Cofactor11 : (∑ i∈Finset.range 32,row20CofactorSlice (352+i))=254731507529224 := by
  decide +kernel
private theorem row20Cofactor12 : (∑ i∈Finset.range 32,row20CofactorSlice (384+i))=251781641966856 := by
  decide +kernel
private theorem row20Cofactor13 : (∑ i∈Finset.range 32,row20CofactorSlice (416+i))=248848956224520 := by
  decide +kernel
private theorem row20Cofactor14 : (∑ i∈Finset.range 32,row20CofactorSlice (448+i))=245933450302216 := by
  decide +kernel
private theorem row20Cofactor15 : (∑ i∈Finset.range 32,row20CofactorSlice (480+i))=243035124199944 := by
  decide +kernel
private theorem row20Cofactor16 : (∑ i∈Finset.range 32,row20CofactorSlice (512+i))=240153977917704 := by
  decide +kernel
private theorem row20Cofactor17 : (∑ i∈Finset.range 32,row20CofactorSlice (544+i))=237290011455496 := by
  decide +kernel
private theorem row20Cofactor18 : (∑ i∈Finset.range 32,row20CofactorSlice (576+i))=234443224813320 := by
  decide +kernel
private theorem row20Cofactor19 : (∑ i∈Finset.range 32,row20CofactorSlice (608+i))=231613617991176 := by
  decide +kernel
private theorem row20Cofactor20 : (∑ i∈Finset.range 32,row20CofactorSlice (640+i))=228801190989064 := by
  decide +kernel
private theorem row20Cofactor21 : (∑ i∈Finset.range 32,row20CofactorSlice (672+i))=226005943806984 := by
  decide +kernel
private theorem row20Cofactor22 : (∑ i∈Finset.range 32,row20CofactorSlice (704+i))=223227876444936 := by
  decide +kernel
private theorem row20Cofactor23 : (∑ i∈Finset.range 32,row20CofactorSlice (736+i))=220466988902920 := by
  decide +kernel
private theorem row20Cofactor24 : (∑ i∈Finset.range 32,row20CofactorSlice (768+i))=217723281180936 := by
  decide +kernel
private theorem row20Cofactor25 : (∑ i∈Finset.range 32,row20CofactorSlice (800+i))=214996753278984 := by
  decide +kernel
private theorem row20Cofactor26 : (∑ i∈Finset.range 32,row20CofactorSlice (832+i))=212287405197064 := by
  decide +kernel
private theorem row20Cofactor27 : (∑ i∈Finset.range 32,row20CofactorSlice (864+i))=209595236935176 := by
  decide +kernel
private theorem row20Cofactor28 : (∑ i∈Finset.range 32,row20CofactorSlice (896+i))=206920248493320 := by
  decide +kernel
private theorem row20Cofactor29 : (∑ i∈Finset.range 32,row20CofactorSlice (928+i))=204262439871496 := by
  decide +kernel
private theorem row20Cofactor30 : (∑ i∈Finset.range 32,row20CofactorSlice (960+i))=201621811069704 := by
  decide +kernel
private theorem row20Cofactor31 : (∑ i∈Finset.range 32,row20CofactorSlice (992+i))=198998362087944 := by
  decide +kernel
private theorem row20Cofactor32 : (∑ i∈Finset.range 14,row20CofactorSlice (1024+i))=83170068385274 := by
  decide +kernel

private theorem row20Cofactor_count : fastShearCount 1048575 6163065511 1037 5875 267126=7837560256769333 := by
  have p0 : (∑ i∈Finset.range 32,row20CofactorSlice i)=288313896095555 := by simpa only [Nat.zero_add] using row20Cofactor0
  have p1 : (∑ i∈Finset.range 64,row20CofactorSlice i)=573488949350219 := join row20CofactorSlice 32 32 288313896095555 285175053254664 p0 row20Cofactor1
  have p2 : (∑ i∈Finset.range 96,row20CofactorSlice i)=855542338842195 := join row20CofactorSlice 64 32 573488949350219 282053389491976 p1 row20Cofactor2
  have p3 : (∑ i∈Finset.range 128,row20CofactorSlice i)=1134491244391515 := join row20CofactorSlice 96 32 855542338842195 278948905549320 p2 row20Cofactor3
  have p4 : (∑ i∈Finset.range 160,row20CofactorSlice i)=1410352845818211 := join row20CofactorSlice 128 32 1134491244391515 275861601426696 p3 row20Cofactor4
  have p5 : (∑ i∈Finset.range 192,row20CofactorSlice i)=1683144322942315 := join row20CofactorSlice 160 32 1410352845818211 272791477124104 p4 row20Cofactor5
  have p6 : (∑ i∈Finset.range 224,row20CofactorSlice i)=1952882855583859 := join row20CofactorSlice 192 32 1683144322942315 269738532641544 p5 row20Cofactor6
  have p7 : (∑ i∈Finset.range 256,row20CofactorSlice i)=2219585623562875 := join row20CofactorSlice 224 32 1952882855583859 266702767979016 p6 row20Cofactor7
  have p8 : (∑ i∈Finset.range 288,row20CofactorSlice i)=2483269806699395 := join row20CofactorSlice 256 32 2219585623562875 263684183136520 p7 row20Cofactor8
  have p9 : (∑ i∈Finset.range 320,row20CofactorSlice i)=2743952584813451 := join row20CofactorSlice 288 32 2483269806699395 260682778114056 p8 row20Cofactor9
  have p10 : (∑ i∈Finset.range 352,row20CofactorSlice i)=3001651137725075 := join row20CofactorSlice 320 32 2743952584813451 257698552911624 p9 row20Cofactor10
  have p11 : (∑ i∈Finset.range 384,row20CofactorSlice i)=3256382645254299 := join row20CofactorSlice 352 32 3001651137725075 254731507529224 p10 row20Cofactor11
  have p12 : (∑ i∈Finset.range 416,row20CofactorSlice i)=3508164287221155 := join row20CofactorSlice 384 32 3256382645254299 251781641966856 p11 row20Cofactor12
  have p13 : (∑ i∈Finset.range 448,row20CofactorSlice i)=3757013243445675 := join row20CofactorSlice 416 32 3508164287221155 248848956224520 p12 row20Cofactor13
  have p14 : (∑ i∈Finset.range 480,row20CofactorSlice i)=4002946693747891 := join row20CofactorSlice 448 32 3757013243445675 245933450302216 p13 row20Cofactor14
  have p15 : (∑ i∈Finset.range 512,row20CofactorSlice i)=4245981817947835 := join row20CofactorSlice 480 32 4002946693747891 243035124199944 p14 row20Cofactor15
  have p16 : (∑ i∈Finset.range 544,row20CofactorSlice i)=4486135795865539 := join row20CofactorSlice 512 32 4245981817947835 240153977917704 p15 row20Cofactor16
  have p17 : (∑ i∈Finset.range 576,row20CofactorSlice i)=4723425807321035 := join row20CofactorSlice 544 32 4486135795865539 237290011455496 p16 row20Cofactor17
  have p18 : (∑ i∈Finset.range 608,row20CofactorSlice i)=4957869032134355 := join row20CofactorSlice 576 32 4723425807321035 234443224813320 p17 row20Cofactor18
  have p19 : (∑ i∈Finset.range 640,row20CofactorSlice i)=5189482650125531 := join row20CofactorSlice 608 32 4957869032134355 231613617991176 p18 row20Cofactor19
  have p20 : (∑ i∈Finset.range 672,row20CofactorSlice i)=5418283841114595 := join row20CofactorSlice 640 32 5189482650125531 228801190989064 p19 row20Cofactor20
  have p21 : (∑ i∈Finset.range 704,row20CofactorSlice i)=5644289784921579 := join row20CofactorSlice 672 32 5418283841114595 226005943806984 p20 row20Cofactor21
  have p22 : (∑ i∈Finset.range 736,row20CofactorSlice i)=5867517661366515 := join row20CofactorSlice 704 32 5644289784921579 223227876444936 p21 row20Cofactor22
  have p23 : (∑ i∈Finset.range 768,row20CofactorSlice i)=6087984650269435 := join row20CofactorSlice 736 32 5867517661366515 220466988902920 p22 row20Cofactor23
  have p24 : (∑ i∈Finset.range 800,row20CofactorSlice i)=6305707931450371 := join row20CofactorSlice 768 32 6087984650269435 217723281180936 p23 row20Cofactor24
  have p25 : (∑ i∈Finset.range 832,row20CofactorSlice i)=6520704684729355 := join row20CofactorSlice 800 32 6305707931450371 214996753278984 p24 row20Cofactor25
  have p26 : (∑ i∈Finset.range 864,row20CofactorSlice i)=6732992089926419 := join row20CofactorSlice 832 32 6520704684729355 212287405197064 p25 row20Cofactor26
  have p27 : (∑ i∈Finset.range 896,row20CofactorSlice i)=6942587326861595 := join row20CofactorSlice 864 32 6732992089926419 209595236935176 p26 row20Cofactor27
  have p28 : (∑ i∈Finset.range 928,row20CofactorSlice i)=7149507575354915 := join row20CofactorSlice 896 32 6942587326861595 206920248493320 p27 row20Cofactor28
  have p29 : (∑ i∈Finset.range 960,row20CofactorSlice i)=7353770015226411 := join row20CofactorSlice 928 32 7149507575354915 204262439871496 p28 row20Cofactor29
  have p30 : (∑ i∈Finset.range 992,row20CofactorSlice i)=7555391826296115 := join row20CofactorSlice 960 32 7353770015226411 201621811069704 p29 row20Cofactor30
  have p31 : (∑ i∈Finset.range 1024,row20CofactorSlice i)=7754390188384059 := join row20CofactorSlice 992 32 7555391826296115 198998362087944 p30 row20Cofactor31
  have p32 : (∑ i∈Finset.range 1038,row20CofactorSlice i)=7837560256769333 := join row20CofactorSlice 1024 14 7754390188384059 83170068385274 p31 row20Cofactor32
  exact p32

private def plan20 : ExteriorPlan := ⟨2000,1038,12,120,460,5879⟩

private theorem row20_endpoint : plan20.numeric 1048575 5510000 1482269 2097152 250511 8892 267126 := by
  unfold ExteriorPlan.numeric
  dsimp only
  rw [show plan20.weight 1482269 2097152 250511 8892=6168575511 by decide,
    show 6168575511-5510000=6163065511 by decide,
    show plan20.s=1038 by rfl, show plan20.J=5879 by rfl,
    show 1038-1=1037 by decide, show 5879-4=5875 by decide]
  rw [fastShearCount_eq _ _ _ _ _ (by decide),fastShearCount_eq _ _ _ _ _ (by decide),
    row20Source_count,row20Cofactor_count]
  simp only [←B6401IntSmallCerts.rankKerDFast_eq]
  decide +kernel


structure ExteriorPlan.Good (T : ExteriorPlan) (n r t : ℕ) : Prop where
  slope : 1≤T.s
  bsmall : T.b≤T.m
  psmall : T.p≤T.d
  rsmall : r-1≤n
  load_pos : 0<(T.m-T.b)*1482269+T.b*2097152+T.p*(r-1)+T.d*(n-(r-1))
  cap : T.J+4*T.s≤10031
  budget : T.numeric 1048575 5510000 1482269 2097152 n r t

theorem exterior_ticket_of_cell {l h n r t : ℕ} (row : (l,h,n,r)∈highCells) (hi : t≤h) :
    ∃ T : ExteriorPlan, T.Good n r t := by
  simp only [highCells,List.mem_cons,List.not_mem_nil,or_false] at row
  rcases row with row|row|row|row|row|row|row|row|row|row|row|row|row|row|row|row|row|row|row|row|row
  · have eq : l=219365 ∧ h=225335 ∧ n=181106 ∧ r=7492 := by simpa only [Prod.mk.injEq] using row
    obtain ⟨_,rfl,rfl,rfl⟩ := eq
    refine ⟨plan0,⟨by decide,by decide,by decide,by decide,by decide,by decide,?_⟩⟩
    exact ExteriorPlan.numeric_anti _ _ _ _ _ _ _ _ _ hi
      (by decide) (by decide) (by decide) (by decide) (by decide) row00_endpoint
  · have eq : l=225336 ∧ h=231305 ∧ n=190062 ∧ r=7684 := by simpa only [Prod.mk.injEq] using row
    obtain ⟨_,rfl,rfl,rfl⟩ := eq
    refine ⟨plan1,⟨by decide,by decide,by decide,by decide,by decide,by decide,?_⟩⟩
    exact ExteriorPlan.numeric_anti _ _ _ _ _ _ _ _ _ hi
      (by decide) (by decide) (by decide) (by decide) (by decide) row01_endpoint
  · have eq : l=231306 ∧ h=234290 ∧ n=199017 ∧ r=7872 := by simpa only [Prod.mk.injEq] using row
    obtain ⟨_,rfl,rfl,rfl⟩ := eq
    refine ⟨plan2,⟨by decide,by decide,by decide,by decide,by decide,by decide,?_⟩⟩
    exact ExteriorPlan.numeric_anti _ _ _ _ _ _ _ _ _ hi
      (by decide) (by decide) (by decide) (by decide) (by decide) row02_endpoint
  · have eq : l=234291 ∧ h=237275 ∧ n=203495 ∧ r=7965 := by simpa only [Prod.mk.injEq] using row
    obtain ⟨_,rfl,rfl,rfl⟩ := eq
    refine ⟨plan3,⟨by decide,by decide,by decide,by decide,by decide,by decide,?_⟩⟩
    exact ExteriorPlan.numeric_anti _ _ _ _ _ _ _ _ _ hi
      (by decide) (by decide) (by decide) (by decide) (by decide) row03_endpoint
  · have eq : l=237276 ∧ h=240260 ∧ n=207972 ∧ r=8057 := by simpa only [Prod.mk.injEq] using row
    obtain ⟨_,rfl,rfl,rfl⟩ := eq
    refine ⟨plan4,⟨by decide,by decide,by decide,by decide,by decide,by decide,?_⟩⟩
    exact ExteriorPlan.numeric_anti _ _ _ _ _ _ _ _ _ hi
      (by decide) (by decide) (by decide) (by decide) (by decide) row04_endpoint
  · have eq : l=240261 ∧ h=243245 ∧ n=212450 ∧ r=8148 := by simpa only [Prod.mk.injEq] using row
    obtain ⟨_,rfl,rfl,rfl⟩ := eq
    refine ⟨plan5,⟨by decide,by decide,by decide,by decide,by decide,by decide,?_⟩⟩
    exact ExteriorPlan.numeric_anti _ _ _ _ _ _ _ _ _ hi
      (by decide) (by decide) (by decide) (by decide) (by decide) row05_endpoint
  · have eq : l=243246 ∧ h=246231 ∧ n=216927 ∧ r=8238 := by simpa only [Prod.mk.injEq] using row
    obtain ⟨_,rfl,rfl,rfl⟩ := eq
    refine ⟨plan6,⟨by decide,by decide,by decide,by decide,by decide,by decide,?_⟩⟩
    exact ExteriorPlan.numeric_anti _ _ _ _ _ _ _ _ _ hi
      (by decide) (by decide) (by decide) (by decide) (by decide) row06_endpoint
  · have eq : l=246232 ∧ h=249216 ∧ n=221406 ∧ r=8328 := by simpa only [Prod.mk.injEq] using row
    obtain ⟨_,rfl,rfl,rfl⟩ := eq
    refine ⟨plan7,⟨by decide,by decide,by decide,by decide,by decide,by decide,?_⟩⟩
    exact ExteriorPlan.numeric_anti _ _ _ _ _ _ _ _ _ hi
      (by decide) (by decide) (by decide) (by decide) (by decide) row07_endpoint
  · have eq : l=249217 ∧ h=250709 ∧ n=225884 ∧ r=8417 := by simpa only [Prod.mk.injEq] using row
    obtain ⟨_,rfl,rfl,rfl⟩ := eq
    refine ⟨plan8,⟨by decide,by decide,by decide,by decide,by decide,by decide,?_⟩⟩
    exact ExteriorPlan.numeric_anti _ _ _ _ _ _ _ _ _ hi
      (by decide) (by decide) (by decide) (by decide) (by decide) row08_endpoint
  · have eq : l=250710 ∧ h=252201 ∧ n=228123 ∧ r=8461 := by simpa only [Prod.mk.injEq] using row
    obtain ⟨_,rfl,rfl,rfl⟩ := eq
    refine ⟨plan9,⟨by decide,by decide,by decide,by decide,by decide,by decide,?_⟩⟩
    exact ExteriorPlan.numeric_anti _ _ _ _ _ _ _ _ _ hi
      (by decide) (by decide) (by decide) (by decide) (by decide) row09_endpoint
  · have eq : l=252202 ∧ h=253694 ∧ n=230361 ∧ r=8505 := by simpa only [Prod.mk.injEq] using row
    obtain ⟨_,rfl,rfl,rfl⟩ := eq
    refine ⟨plan10,⟨by decide,by decide,by decide,by decide,by decide,by decide,?_⟩⟩
    exact ExteriorPlan.numeric_anti _ _ _ _ _ _ _ _ _ hi
      (by decide) (by decide) (by decide) (by decide) (by decide) row10_endpoint
  · have eq : l=253695 ∧ h=255186 ∧ n=232601 ∧ r=8548 := by simpa only [Prod.mk.injEq] using row
    obtain ⟨_,rfl,rfl,rfl⟩ := eq
    refine ⟨plan11,⟨by decide,by decide,by decide,by decide,by decide,by decide,?_⟩⟩
    exact ExteriorPlan.numeric_anti _ _ _ _ _ _ _ _ _ hi
      (by decide) (by decide) (by decide) (by decide) (by decide) row11_endpoint
  · have eq : l=255187 ∧ h=256679 ∧ n=234839 ∧ r=8592 := by simpa only [Prod.mk.injEq] using row
    obtain ⟨_,rfl,rfl,rfl⟩ := eq
    refine ⟨plan12,⟨by decide,by decide,by decide,by decide,by decide,by decide,?_⟩⟩
    exact ExteriorPlan.numeric_anti _ _ _ _ _ _ _ _ _ hi
      (by decide) (by decide) (by decide) (by decide) (by decide) row12_endpoint
  · have eq : l=256680 ∧ h=258171 ∧ n=237078 ∧ r=8635 := by simpa only [Prod.mk.injEq] using row
    obtain ⟨_,rfl,rfl,rfl⟩ := eq
    refine ⟨plan13,⟨by decide,by decide,by decide,by decide,by decide,by decide,?_⟩⟩
    exact ExteriorPlan.numeric_anti _ _ _ _ _ _ _ _ _ hi
      (by decide) (by decide) (by decide) (by decide) (by decide) row13_endpoint
  · have eq : l=258172 ∧ h=259664 ∧ n=239316 ∧ r=8678 := by simpa only [Prod.mk.injEq] using row
    obtain ⟨_,rfl,rfl,rfl⟩ := eq
    refine ⟨plan14,⟨by decide,by decide,by decide,by decide,by decide,by decide,?_⟩⟩
    exact ExteriorPlan.numeric_anti _ _ _ _ _ _ _ _ _ hi
      (by decide) (by decide) (by decide) (by decide) (by decide) row14_endpoint
  · have eq : l=259665 ∧ h=261156 ∧ n=241556 ∧ r=8721 := by simpa only [Prod.mk.injEq] using row
    obtain ⟨_,rfl,rfl,rfl⟩ := eq
    refine ⟨plan15,⟨by decide,by decide,by decide,by decide,by decide,by decide,?_⟩⟩
    exact ExteriorPlan.numeric_anti _ _ _ _ _ _ _ _ _ hi
      (by decide) (by decide) (by decide) (by decide) (by decide) row15_endpoint
  · have eq : l=261157 ∧ h=262649 ∧ n=243794 ∧ r=8764 := by simpa only [Prod.mk.injEq] using row
    obtain ⟨_,rfl,rfl,rfl⟩ := eq
    refine ⟨plan16,⟨by decide,by decide,by decide,by decide,by decide,by decide,?_⟩⟩
    exact ExteriorPlan.numeric_anti _ _ _ _ _ _ _ _ _ hi
      (by decide) (by decide) (by decide) (by decide) (by decide) row16_endpoint
  · have eq : l=262650 ∧ h=264141 ∧ n=246033 ∧ r=8807 := by simpa only [Prod.mk.injEq] using row
    obtain ⟨_,rfl,rfl,rfl⟩ := eq
    refine ⟨plan17,⟨by decide,by decide,by decide,by decide,by decide,by decide,?_⟩⟩
    exact ExteriorPlan.numeric_anti _ _ _ _ _ _ _ _ _ hi
      (by decide) (by decide) (by decide) (by decide) (by decide) row17_endpoint
  · have eq : l=264142 ∧ h=264888 ∧ n=248271 ∧ r=8849 := by simpa only [Prod.mk.injEq] using row
    obtain ⟨_,rfl,rfl,rfl⟩ := eq
    refine ⟨plan18,⟨by decide,by decide,by decide,by decide,by decide,by decide,?_⟩⟩
    exact ExteriorPlan.numeric_anti _ _ _ _ _ _ _ _ _ hi
      (by decide) (by decide) (by decide) (by decide) (by decide) row18_endpoint
  · have eq : l=264889 ∧ h=265634 ∧ n=249392 ∧ r=8871 := by simpa only [Prod.mk.injEq] using row
    obtain ⟨_,rfl,rfl,rfl⟩ := eq
    refine ⟨plan19,⟨by decide,by decide,by decide,by decide,by decide,by decide,?_⟩⟩
    exact ExteriorPlan.numeric_anti _ _ _ _ _ _ _ _ _ hi
      (by decide) (by decide) (by decide) (by decide) (by decide) row19_endpoint
  · have eq : l=265635 ∧ h=267126 ∧ n=250511 ∧ r=8892 := by simpa only [Prod.mk.injEq] using row
    obtain ⟨_,rfl,rfl,rfl⟩ := eq
    refine ⟨plan20,⟨by decide,by decide,by decide,by decide,by decide,by decide,?_⟩⟩
    exact ExteriorPlan.numeric_anti _ _ _ _ _ _ _ _ _ hi
      (by decide) (by decide) (by decide) (by decide) (by decide) row20_endpoint

end ProximityPrize.SubmissionBinaryLower.B6407MixedRegular
