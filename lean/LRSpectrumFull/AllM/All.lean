/- Generated: header table and splitting tree. -/
import LRSpectrumFull.AllM.Cert000
import LRSpectrumFull.AllM.Cert001
import LRSpectrumFull.AllM.Cert002
import LRSpectrumFull.AllM.Cert003
import LRSpectrumFull.AllM.Cert004
import LRSpectrumFull.AllM.Cert005
import LRSpectrumFull.AllM.Cert006
import LRSpectrumFull.AllM.Cert007
import LRSpectrumFull.AllM.Cert008
import LRSpectrumFull.AllM.Cert009
import LRSpectrumFull.AllM.Cert010
import LRSpectrumFull.AllM.Cert011
import LRSpectrumFull.AllM.Cert012
import LRSpectrumFull.AllM.Cert013
import LRSpectrumFull.AllM.Cert014
import LRSpectrumFull.AllM.Cert015
import LRSpectrumFull.AllM.Cert016
import LRSpectrumFull.AllM.Cert017
import LRSpectrumFull.AllM.Cert018
import LRSpectrumFull.AllM.Cert019
import LRSpectrumFull.AllM.Cert020
import LRSpectrumFull.AllM.Cert021
import LRSpectrumFull.AllM.Cert022
import LRSpectrumFull.AllM.Cert023
import LRSpectrumFull.AllM.Cert024
import LRSpectrumFull.AllM.Cert025
import LRSpectrumFull.AllM.Cert026
import LRSpectrumFull.AllM.Cert027
import LRSpectrumFull.AllM.Cert028
import LRSpectrumFull.AllM.Cert029
import LRSpectrumFull.AllM.Cert030
import LRSpectrumFull.AllM.Cert031
import LRSpectrumFull.AllM.Cert032
import LRSpectrumFull.AllM.Cert033
import LRSpectrumFull.AllM.Cert034
import LRSpectrumFull.AllM.Cert035
import LRSpectrumFull.AllM.Cert036
import LRSpectrumFull.AllM.Cert037
import LRSpectrumFull.AllM.Cert038
import LRSpectrumFull.AllM.Cert039
import LRSpectrumFull.AllM.Cert040
import LRSpectrumFull.AllM.Cert041
import LRSpectrumFull.AllM.Cert042
import LRSpectrumFull.AllM.Cert043
import LRSpectrumFull.AllM.Cert044

namespace LRSpectrumFull.AllM

def hdrs : List Hdr := [
  (70,59,339), (210,179,389), (210,89,299), (420,419,419), (168,23,359), (2520,779,779),
  (360,299,299), (6930,1619,1619), (770,289,289), (495,224,224), (5544,3635,3635), (616,611,611),
  (693,359,359), (6930,2879,2879), (13860,5399,5399), (660,659,659), (693,44,737), (520,299,299),
  (130,69,329), (780,359,359), (273,233,779), (468,107,575), (4680,1259,5939), (585,314,314),
  (1560,539,539), (3432,1739,1739), (1001,716,716), (1170,629,629), (1430,529,529), (840,239,239),
  (2520,1499,1499), (126,71,323), (70,47,327), (420,167,167), (420,287,287), (420,347,347),
  (70,57,267), (180,47,767), (2772,2075,2075), (154,129,283), (616,31,647), (1386,1319,1319),
  (4620,1067,1067), (231,122,122), (88,79,255), (616,311,311), (154,59,367), (198,5,203),
  (520,247,247), (5460,2747,2747), (260,207,207), (117,68,302), (60060,20807,20807), (1170,167,167),
  (120120,11567,11567), (520,287,287), (520,447,447), (1287,347,347), (660,527,527), (693,143,143),
  (99,26,224), (792,71,863), (1980,1007,1007), (2772,1151,1151), (660,467,1127), (616,227,227),
  (13860,647,647), (1980,1367,1367), (5460,3167,3167), (1560,1307,1307), (4680,4067,4067), (1287,431,431),
  (130,97,357), (10920,6107,6107), (1144,651,651), (520,187,187), (5460,1907,1907), (10296,7163,7163),
  (990,167,167), (198,113,707), (1144,1131,1131), (390,197,587), (1820,1067,1067), (1144,611,611),
  (1170,437,437), (280,107,387), (280,247,247), (210,35,245), (420,95,95), (35,15,85),
  (420,215,215), (105,65,170), (210,125,125), (70,45,255), (35,3,108), (84,35,371),
  (70,53,193), (210,113,113), (40,3,163), (210,131,131), (105,86,86), (70,41,181),
  (120,71,191), (360,11,371), (2520,2411,2411), (440,251,691), (990,671,671), (3960,3731,3731),
  (495,356,356), (1320,611,611), (1260,491,1751), (2520,851,851), (2520,1691,1691), (60,29,269),
  (210,173,173), (24,17,113), (1260,413,1673), (126,77,455), (660,593,593), (1386,1001,1001),
  (693,56,749), (693,497,497), (330,113,773), (198,137,731), (1848,413,413), (693,623,623),
  (495,173,668), (1848,581,2429), (168,125,461), (280,93,373), (40,21,141), (120,77,77),
  (210,117,117), (105,87,87), (210,207,207), (840,237,237), (120,57,177), (420,105,525),
  (420,285,285), (84,9,345), (140,125,265), (40,5,165), (840,585,585), (84,33,369),
  (420,153,573), (210,63,273), (210,123,123), (210,183,183), (210,111,111), (315,171,171),
  (63,3,129), (126,87,339), (504,393,897), (315,36,351), (336,225,561), (1008,57,1065),
  (315,81,81), (252,165,165), (630,501,1131), (315,126,126), (252,21,273), (504,105,609),
  (420,69,489), (210,129,129), (420,249,669), (420,309,309), (168,21,357), (840,609,609),
  (60,15,135), (60,27,267), (210,201,411), (24,3,99), (360,111,471), (180,51,771),
  (168,135,303), (420,39,459), (420,99,519), (252,147,147), (1260,1239,1239), (2520,159,2679),
  (180,99,279), (126,75,453), (60,7,247), (210,55,265), (210,175,175), (420,355,355),
  (420,415,835), (120,115,115), (180,115,295), (63,4,130), (1386,109,109), (693,298,298),
  (693,46,739), (3080,2335,2335), (495,280,280), (1386,1117,1117), (990,865,865), (1848,151,1999),
  (1386,361,361), (1008,991,991), (6160,4855,4855), (105,58,163), (84,7,343), (40,23,183),
  (84,31,283), (420,151,571), (210,61,271), (420,331,331), (120,91,331), (840,631,631),
  (210,19,229), (840,799,799), (315,64,379), (252,211,211), (693,673,673), (495,169,664),
  (198,115,709), (1386,1051,1051), (198,7,205), (1386,547,547), (3465,2374,2374), (264,43,307),
  (66,55,121), (990,529,529), (840,319,1159), (231,67,298), (1980,79,2059), (198,25,223),
  (693,655,655), (5544,2923,2923), (616,515,515), (440,139,579), (195,34,424), (715,224,224),
  (1680,1579,1579), (5040,739,5779), (1170,919,919), (117,82,316), (280,279,279), (504,139,1147),
  (630,559,559), (840,79,79), (1260,499,1759), (630,79,709), (990,739,739), (693,226,226),
  (2310,1549,1549), (8580,4639,4639), (60060,10579,10579), (2184,1171,1171), (1430,239,1669), (143,8,294),
  (208,107,939), (624,571,571), (80080,62939,62939), (4290,709,709), (2574,973,973), (715,379,379),
  (5720,5219,5219), (1430,49,1479), (143,27,313), (286,5,291), (16380,5959,5959), (3640,1619,1619),
  (5720,4899,4899), (1680,499,2179), (20592,3403,3403), (6864,6571,6571), (572,419,419), (858,661,661),
  (2145,1189,1189), (2145,1024,1024), (1040,379,379), (60,25,205), (210,49,469), (420,109,109),
  (420,169,169), (420,289,289), (420,349,769), (105,37,142), (420,97,517), (420,217,217),
  (420,277,277), (630,577,577), (180,157,337), (180,97,277), (2520,733,733), (180,133,313),
  (315,208,208), (840,253,1093), (280,113,113), (840,133,973), (180,13,733), (126,91,469),
  (168,97,433), (126,97,601), (990,703,703), (693,496,496), (660,13,673), (154,69,685),
  (88,37,213), (9240,7573,7573), (990,523,523), (1386,1063,1063), (9240,5893,5893), (990,163,163),
  (120,1,121), (30,22,172), (30,28,208), (70,46,326), (84,10,430), (120,106,226),
  (40,6,206), (84,34,370), (420,154,994), (420,214,214), (210,64,274), (210,124,124),
  (210,184,184), (210,70,280), (210,130,130), (420,250,670), (840,310,1150), (840,730,1570),
  (60,16,136), (420,40,460), (420,100,520), (24,4,124), (840,640,1480), (180,100,280),
  (126,76,454), (9240,160,9400), (99,7,304), (495,250,250), (3960,3760,3760), (660,340,340),
  (132,88,88), (495,430,430), (616,608,608), (1320,400,400), (1980,1600,1600), (780,640,1420),
  (12870,6910,6910), (1560,1480,1480), (1144,288,288), (585,565,565), (5720,1960,1960), (1287,79,1366),
  (117,70,304), (780,100,880), (4290,1300,1300), (2340,160,2500), (5720,2400,2400), (585,25,610),
  (60,8,308), (30,2,152), (420,356,356), (420,416,836), (120,116,116), (630,236,236),
  (63,5,194), (792,656,656), (198,8,206), (1848,152,2000), (231,131,131), (660,176,836),
  (1848,320,320), (1540,376,376), (77,47,201), (3960,3536,3536), (154,138,754), (84,8,344),
  (70,54,194), (168,56,224), (40,4,164), (40,24,184), (210,20,230), (420,140,140),
  (70,60,340), (210,110,320), (840,80,80), (120,20,140), (60,26,206), (420,110,110),
  (840,290,1130), (120,110,110), (420,98,518), (420,218,218), (420,278,278), (70,48,328),
  (120,98,218), (180,158,338), (180,98,278), (2520,1838,1838), (280,94,374), (2520,734,734),
  (180,134,314), (126,20,146), (280,114,114), (90,74,254), (840,134,974), (120,74,314),
  (180,14,734), (168,98,434), (60,30,270), (210,114,114), (210,174,174), (420,354,354),
  (168,78,246), (168,126,462), (70,42,182), (40,22,182), (24,18,114), (210,18,228),
  (70,58,268), (210,168,168), (840,558,1398), (30,6,216), (420,288,288), (420,348,348),
  (84,36,372), (420,72,492), (420,132,552), (120,72,312), (315,207,207), (231,186,186),
  (660,132,792), (660,12,672), (231,123,123), (88,36,212), (198,114,708), (495,357,357),
  (396,204,204), (1320,612,612), (616,228,228), (154,130,438), (180,12,732), (2520,852,852),
  (2520,1692,1692), (420,0,420), (420,180,180), (420,300,300), (420,360,360), (120,0,120),
  (840,660,660)]

def chunks : List (List LeafD) := [
  cert000,
  cert001,
  cert002,
  cert003,
  cert004,
  cert005,
  cert006,
  cert007,
  cert008,
  cert009,
  cert010,
  cert011,
  cert012,
  cert013,
  cert014,
  cert015,
  cert016,
  cert017,
  cert018,
  cert019,
  cert020,
  cert021,
  cert022,
  cert023,
  cert024,
  cert025,
  cert026,
  cert027,
  cert028,
  cert029,
  cert030,
  cert031,
  cert032,
  cert033,
  cert034,
  cert035,
  cert036,
  cert037,
  cert038,
  cert039,
  cert040,
  cert041,
  cert042,
  cert043,
  cert044]

theorem chunks_ok : ∀ c ∈ chunks, c.all leafOK = true := by
  unfold chunks
  simp only [List.forall_mem_cons]
  exact ⟨cert000_ok,
    cert001_ok,
    cert002_ok,
    cert003_ok,
    cert004_ok,
    cert005_ok,
    cert006_ok,
    cert007_ok,
    cert008_ok,
    cert009_ok,
    cert010_ok,
    cert011_ok,
    cert012_ok,
    cert013_ok,
    cert014_ok,
    cert015_ok,
    cert016_ok,
    cert017_ok,
    cert018_ok,
    cert019_ok,
    cert020_ok,
    cert021_ok,
    cert022_ok,
    cert023_ok,
    cert024_ok,
    cert025_ok,
    cert026_ok,
    cert027_ok,
    cert028_ok,
    cert029_ok,
    cert030_ok,
    cert031_ok,
    cert032_ok,
    cert033_ok,
    cert034_ok,
    cert035_ok,
    cert036_ok,
    cert037_ok,
    cert038_ok,
    cert039_ok,
    cert040_ok,
    cert041_ok,
    cert042_ok,
    cert043_ok,
    cert044_ok,
    List.forall_mem_nil _⟩

theorem hdrs_eq : hdrs = chunks.flatMap (fun c => c.map LeafD.hdr) := by decide +kernel

theorem hdrs_valid : ∀ x ∈ hdrs, Valid x := by
  intro x hx
  rw [hdrs_eq] at hx
  obtain ⟨c, hc, hxc⟩ := List.mem_flatMap.1 hx
  exact valid_of_all c (chunks_ok c hc) x hxc

def tree : Tree :=
 .split 2 [
  .split 2 [
   .split 2 [
    .split 5 [
     .split 3 [
      .leaf 443,
      .split 3 [
       .split 7 [
        .leaf 325,
        .leaf 89,
        .leaf 189,
        .leaf 319,
        .leaf 328,
        .leaf 330,
        .leaf 326],
       .split 7 [
        .split 11 [
         .leaf 331,
         .leaf 332,
         .leaf 333,
         .leaf 334,
         .leaf 335,
         .leaf 336,
         .leaf 337,
         .split 13 [
          .leaf 341,
          .leaf 342,
          .leaf 343,
          .leaf 344,
          .leaf 345,
          .leaf 346,
          .leaf 347,
          .leaf 348,
          .leaf 349,
          .leaf 350,
          .leaf 351,
          .leaf 352,
          .leaf 353],
         .leaf 338,
         .leaf 339,
         .leaf 340],
        .leaf 326,
        .leaf 325,
        .leaf 89,
        .leaf 320,
        .leaf 319,
        .leaf 328],
       .leaf 329],
      .split 7 [
       .leaf 380,
       .leaf 378,
       .leaf 379,
       .leaf 376,
       .leaf 377,
       .leaf 89,
       .leaf 91]],
     .split 3 [
      .leaf 354,
      .split 7 [
       .leaf 389,
       .leaf 415,
       .leaf 418,
       .leaf 414,
       .leaf 94,
       .leaf 413,
       .leaf 419],
      .leaf 308],
     .split 3 [
      .leaf 324,
      .split 7 [
       .leaf 373,
       .leaf 371,
       .leaf 100,
       .leaf 357,
       .leaf 309,
       .split 3 [
        .split 11 [
         .leaf 361,
         .leaf 362,
         .leaf 363,
         .leaf 364,
         .leaf 365,
         .leaf 366,
         .leaf 367,
         .leaf 368,
         .leaf 60,
         .leaf 369,
         .leaf 370],
        .leaf 359,
        .leaf 360],
       .leaf 356],
      .leaf 417],
     .leaf 375,
     .split 3 [
      .leaf 355,
      .leaf 423,
      .leaf 307]],
    .split 3 [
     .leaf 327,
     .split 5 [
      .split 3 [
       .leaf 436,
       .split 7 [
        .leaf 422,
        .leaf 421,
        .leaf 437,
        .leaf 420,
        .split 11 [
         .leaf 425,
         .leaf 426,
         .leaf 427,
         .leaf 428,
         .leaf 429,
         .leaf 430,
         .leaf 431,
         .leaf 432,
         .leaf 433,
         .leaf 434,
         .leaf 435],
        .leaf 410,
        .leaf 133],
       .split 7 [
        .leaf 410,
        .leaf 133,
        .leaf 422,
        .leaf 421,
        .leaf 438,
        .leaf 420,
        .leaf 424]],
      .leaf 417,
      .split 7 [
       .leaf 378,
       .leaf 440,
       .leaf 441,
       .leaf 439,
       .leaf 89,
       .leaf 444,
       .leaf 442],
      .leaf 374,
      .split 7 [
       .leaf 94,
       .leaf 413,
       .leaf 419,
       .leaf 389,
       .leaf 415,
       .leaf 418,
       .leaf 414]],
     .split 5 [
      .leaf 381,
      .leaf 374,
      .leaf 354,
      .leaf 355,
      .leaf 358]]],
   .split 2 [
    .split 3 [
     .split 5 [
      .leaf 355,
      .leaf 382,
      .split 7 [
       .leaf 89,
       .leaf 91,
       .leaf 384,
       .leaf 378,
       .leaf 383,
       .leaf 376,
       .leaf 403],
      .leaf 401,
      .leaf 390],
     .split 5 [
      .split 7 [
       .leaf 310,
       .leaf 320,
       .leaf 321,
       .leaf 313,
       .leaf 319,
       .leaf 89,
       .leaf 323],
      .split 7 [
       .leaf 313,
       .leaf 314,
       .leaf 316,
       .leaf 398,
       .leaf 310,
       .leaf 315,
       .leaf 317],
      .leaf 308,
      .leaf 307,
      .leaf 311],
     .leaf 412],
    .split 5 [
     .leaf 312,
     .split 7 [
      .split 3 [
       .split 3 [
        .leaf 402,
        .leaf 396,
        .leaf 399],
       .leaf 409,
       .leaf 314],
      .leaf 372,
      .leaf 394,
      .split 3 [
       .leaf 400,
       .leaf 408,
       .leaf 316],
      .split 3 [
       .leaf 406,
       .leaf 313,
       .split 3 [
        .leaf 395,
        .leaf 396,
        .leaf 397]],
      .split 3 [
       .leaf 315,
       .split 3 [
        .leaf 396,
        .leaf 399,
        .leaf 402],
       .leaf 407],
      .split 3 [
       .split 3 [
        .leaf 399,
        .leaf 402,
        .leaf 396],
       .leaf 405,
       .leaf 318]],
     .leaf 411,
     .split 3 [
      .leaf 404,
      .split 7 [
       .leaf 319,
       .leaf 89,
       .leaf 322,
       .leaf 310,
       .leaf 320,
       .leaf 321,
       .leaf 313],
      .leaf 385],
     .split 3 [
      .split 3 [
       .split 7 [
        .leaf 94,
        .leaf 397,
        .leaf 414,
        .leaf 388,
        .leaf 387,
        .leaf 393,
        .leaf 386],
       .leaf 391,
       .leaf 392],
      .split 7 [
       .leaf 408,
       .leaf 414,
       .leaf 94,
       .leaf 413,
       .leaf 416,
       .leaf 389,
       .leaf 415],
      .leaf 308]]]],
  .split 2 [
   .split 2 [
    .split 3 [
     .split 5 [
      .leaf 306,
      .leaf 273,
      .split 7 [
       .leaf 274,
       .leaf 276,
       .leaf 277,
       .leaf 0,
       .leaf 275,
       .leaf 210,
       .leaf 294],
      .split 3 [
       .split 7 [
        .leaf 94,
        .leaf 294,
        .leaf 201,
        .leaf 288,
        .leaf 290,
        .leaf 96,
        .leaf 293],
       .leaf 292,
       .leaf 287],
      .split 3 [
       .leaf 285,
       .split 7 [
        .leaf 281,
        .leaf 283,
        .leaf 294,
        .leaf 279,
        .leaf 32,
        .leaf 36,
        .leaf 282],
       .leaf 284]],
     .split 5 [
      .split 7 [
       .leaf 139,
       .leaf 163,
       .leaf 164,
       .leaf 143,
       .leaf 162,
       .leaf 167,
       .leaf 165],
      .split 7 [
       .leaf 143,
       .leaf 144,
       .leaf 145,
       .leaf 290,
       .leaf 139,
       .leaf 94,
       .leaf 146],
      .leaf 136,
      .split 7 [
       .split 3 [
        .leaf 156,
        .leaf 157,
        .leaf 158],
       .leaf 143,
       .leaf 148,
       .split 3 [
        .leaf 159,
        .leaf 160,
        .leaf 161],
       .split 2 [
        .leaf 154,
        .split 3 [
         .leaf 152,
         .leaf 155,
         .leaf 153]],
       .leaf 139,
       .split 3 [
        .leaf 149,
        .leaf 150,
        .leaf 151]],
      .split 7 [
       .leaf 137,
       .leaf 89,
       .leaf 139,
       .leaf 93,
       .leaf 142,
       .leaf 138,
       .leaf 140]],
     .leaf 115],
    .split 5 [
     .leaf 141,
     .split 7 [
      .split 3 [
       .split 3 [
        .leaf 292,
        .leaf 287,
        .split 11 [
         .leaf 296,
         .leaf 222,
         .leaf 297,
         .leaf 298,
         .leaf 299,
         .leaf 300,
         .leaf 301,
         .leaf 302,
         .leaf 303,
         .leaf 304,
         .leaf 305]],
       .leaf 128,
       .leaf 144],
      .leaf 96,
      .leaf 129,
      .split 3 [
       .leaf 291,
       .split 3 [
        .leaf 116,
        .split 11 [
         .leaf 118,
         .leaf 119,
         .leaf 120,
         .leaf 121,
         .leaf 122,
         .leaf 300,
         .leaf 123,
         .leaf 124,
         .leaf 125,
         .leaf 126,
         .leaf 127],
        .leaf 117],
       .leaf 145],
      .split 3 [
       .leaf 114,
       .leaf 143,
       .split 3 [
        .leaf 286,
        .leaf 287,
        .leaf 288]],
      .leaf 94,
      .split 3 [
       .leaf 289,
       .leaf 97,
       .leaf 147]],
     .leaf 130,
     .split 3 [
      .leaf 113,
      .split 7 [
       .leaf 162,
       .leaf 166,
       .leaf 165,
       .leaf 139,
       .leaf 163,
       .leaf 164,
       .leaf 143],
      .split 7 [
       .leaf 275,
       .leaf 210,
       .leaf 278,
       .leaf 274,
       .leaf 276,
       .leaf 277,
       .leaf 0]],
     .split 3 [
      .split 3 [
       .split 7 [
        .leaf 279,
        .leaf 32,
        .leaf 36,
        .leaf 282,
        .leaf 281,
        .leaf 283,
        .leaf 280],
       .leaf 284,
       .leaf 285],
      .leaf 131,
      .split 7 [
       .leaf 132,
       .leaf 135,
       .leaf 166,
       .leaf 36,
       .leaf 139,
       .leaf 133,
       .leaf 134]]]],
   .split 2 [
    .split 3 [
     .leaf 171,
     .split 5 [
      .split 3 [
       .leaf 103,
       .split 7 [
        .leaf 99,
        .leaf 110,
        .leaf 111,
        .leaf 95,
        .split 11 [
         .leaf 105,
         .leaf 41,
         .leaf 106,
         .leaf 43,
         .leaf 107,
         .leaf 79,
         .leaf 108,
         .leaf 47,
         .leaf 109,
         .leaf 65,
         .leaf 39],
        .leaf 101,
        .leaf 100],
       .split 7 [
        .leaf 101,
        .leaf 100,
        .leaf 99,
        .leaf 31,
        .leaf 112,
        .leaf 95,
        .leaf 104]],
      .split 7 [
       .leaf 87,
       .leaf 89,
       .leaf 91,
       .leaf 93,
       .leaf 88,
       .leaf 90,
       .leaf 92],
      .split 3 [
       .split 7 [
        .leaf 0,
        .leaf 3,
        .leaf 5,
        .leaf 360,
        .leaf 30,
        .leaf 1,
        .leaf 95],
       .split 7 [
        .leaf 1,
        .leaf 95,
        .leaf 0,
        .leaf 3,
        .split 11 [
         .leaf 7,
         .leaf 8,
         .leaf 9,
         .leaf 10,
         .leaf 11,
         .leaf 12,
         .leaf 13,
         .leaf 14,
         .leaf 15,
         .leaf 16,
         .split 13 [
          .leaf 17,
          .leaf 18,
          .leaf 19,
          .leaf 20,
          .leaf 268,
          .leaf 263,
          .leaf 22,
          .leaf 23,
          .leaf 24,
          .leaf 25,
          .leaf 26,
          .leaf 27,
          .leaf 28]],
        .leaf 2,
        .leaf 31],
       .leaf 6],
      .leaf 98,
      .split 3 [
       .split 7 [
        .leaf 85,
        .leaf 32,
        .leaf 36,
        .leaf 35,
        .leaf 34,
        .split 11 [
         .leaf 60,
         .leaf 64,
         .leaf 62,
         .leaf 65,
         .leaf 39,
         .leaf 66,
         .leaf 58,
         .leaf 59,
         .leaf 43,
         .split 13 [
          .leaf 49,
          .leaf 68,
          .leaf 50,
          .leaf 21,
          .leaf 69,
          .leaf 70,
          .leaf 71,
          .leaf 72,
          .leaf 73,
          .leaf 74,
          .leaf 75,
          .leaf 76,
          .leaf 77],
         .leaf 67],
        .leaf 33],
       .leaf 37,
       .split 7 [
        .leaf 35,
        .leaf 34,
        .split 11 [
         .leaf 42,
         .leaf 43,
         .leaf 78,
         .leaf 79,
         .leaf 46,
         .leaf 47,
         .split 13 [
          .leaf 81,
          .leaf 72,
          .leaf 73,
          .leaf 82,
          .leaf 75,
          .leaf 57,
          .leaf 83,
          .leaf 49,
          .leaf 84,
          .leaf 50,
          .leaf 51,
          .leaf 69,
          .leaf 53],
         .leaf 65,
         .leaf 39,
         .split 13 [
          .leaf 76,
          .leaf 80,
          .leaf 49,
          .leaf 84,
          .leaf 50,
          .leaf 51,
          .leaf 69,
          .leaf 53,
          .leaf 81,
          .leaf 72,
          .leaf 73,
          .leaf 82,
          .leaf 75],
         .leaf 58],
        .leaf 33,
        .leaf 85,
        .leaf 360,
        .leaf 36]]],
     .split 5 [
      .split 7 [
       .leaf 210,
       .split 3 [
        .leaf 239,
        .leaf 295,
        .leaf 240],
       .leaf 202,
       .split 3 [
        .leaf 212,
        .leaf 213,
        .split 11 [
         .leaf 214,
         .leaf 227,
         .leaf 215,
         .leaf 216,
         .leaf 217,
         .leaf 218,
         .leaf 219,
         .leaf 220,
         .leaf 221,
         .leaf 222,
         .leaf 223]],
       .split 2 [
        .leaf 265,
        .split 3 [
         .leaf 243,
         .leaf 242,
         .split 11 [
          .leaf 244,
          .split 13 [
           .leaf 272,
           .leaf 266,
           .leaf 262,
           .leaf 17,
           .leaf 232,
           .leaf 233,
           .leaf 264,
           .leaf 267,
           .leaf 249,
           .leaf 236,
           .leaf 237,
           .leaf 253,
           .leaf 263],
          .leaf 245,
          .split 13 [
           .leaf 263,
           .leaf 272,
           .leaf 248,
           .leaf 250,
           .leaf 17,
           .leaf 251,
           .leaf 252,
           .leaf 247,
           .leaf 254,
           .leaf 249,
           .leaf 236,
           .leaf 237,
           .leaf 253],
          .leaf 221,
          .split 13 [
           .leaf 253,
           .leaf 263,
           .leaf 272,
           .leaf 271,
           .leaf 262,
           .leaf 17,
           .leaf 232,
           .leaf 268,
           .leaf 269,
           .leaf 270,
           .leaf 26,
           .leaf 28,
           .leaf 237],
          .leaf 8,
          .split 13 [
           .leaf 237,
           .leaf 253,
           .leaf 255,
           .leaf 257,
           .leaf 259,
           .leaf 261,
           .leaf 17,
           .leaf 232,
           .leaf 252,
           .leaf 256,
           .leaf 258,
           .leaf 260,
           .leaf 236],
          .leaf 231,
          .leaf 246,
          .leaf 222]]],
       .leaf 204,
       .split 2 [
        .split 3 [
         .thr 5779 235 (.split 11 [
           .leaf 192,
           .empty,
           .empty,
           .empty,
           .empty,
           .empty,
           .empty,
           .empty,
           .empty,
           .empty,
           .empty]),
         .split 11 [
          .leaf 221,
          .leaf 225,
          .leaf 227,
          .leaf 216,
          .leaf 218,
          .leaf 230,
          .leaf 222,
          .leaf 226,
          .leaf 215,
          .leaf 228,
          .leaf 229],
         .leaf 189],
        .leaf 234]],
      .leaf 98,
      .leaf 182,
      .leaf 208,
      .leaf 187]],
    .split 5 [
     .split 3 [
      .leaf 182,
      .split 3 [
       .leaf 37,
       .split 7 [
        .leaf 33,
        .leaf 86,
        .leaf 360,
        .leaf 36,
        .leaf 35,
        .leaf 34,
        .split 11 [
         .split 13 [
          .leaf 48,
          .leaf 49,
          .leaf 84,
          .leaf 50,
          .leaf 51,
          .leaf 52,
          .leaf 53,
          .leaf 81,
          .leaf 72,
          .leaf 54,
          .leaf 55,
          .leaf 56,
          .leaf 57],
         .leaf 38,
         .leaf 39,
         .leaf 40,
         .leaf 58,
         .leaf 42,
         .leaf 43,
         .leaf 78,
         .leaf 45,
         .leaf 46,
         .leaf 47]],
       .split 7 [
        .leaf 34,
        .split 11 [
         .leaf 40,
         .leaf 58,
         .leaf 59,
         .leaf 43,
         .leaf 44,
         .leaf 45,
         .leaf 60,
         .leaf 61,
         .leaf 62,
         .leaf 63,
         .leaf 39],
        .leaf 33,
        .leaf 86,
        .leaf 32,
        .leaf 36,
        .leaf 35]],
      .leaf 169],
     .split 3 [
      .leaf 168,
      .split 3 [
       .split 7 [
        .leaf 183,
        .leaf 186,
        .leaf 185,
        .leaf 89,
        .split 2 [
         .split 11 [
          .leaf 190,
          .leaf 191,
          .leaf 193,
          .leaf 194,
          .leaf 196,
          .leaf 198,
          .leaf 222,
          .leaf 44,
          .leaf 200,
          .leaf 195,
          .leaf 197],
         .leaf 199],
        .leaf 184,
        .leaf 93],
       .split 7 [
        .leaf 184,
        .leaf 93,
        .leaf 183,
        .leaf 186,
        .leaf 185,
        .leaf 89,
        .leaf 189],
       .leaf 188],
      .split 7 [
       .leaf 88,
       .leaf 90,
       .leaf 92,
       .leaf 87,
       .leaf 89,
       .leaf 91,
       .leaf 93]],
     .leaf 203,
     .split 3 [
      .split 7 [
       .leaf 204,
       .leaf 205,
       .leaf 206,
       .leaf 101,
       .leaf 202,
       .leaf 209,
       .leaf 207],
      .leaf 102,
      .split 3 [
       .leaf 172,
       .leaf 173,
       .split 7 [
        .leaf 153,
        .leaf 156,
        .leaf 159,
        .leaf 149,
        .leaf 148,
        .leaf 174,
        .leaf 170]]],
     .split 7 [
      .split 3 [
       .leaf 175,
       .leaf 224,
       .leaf 1],
      .split 3 [
       .leaf 241,
       .leaf 4,
       .leaf 174],
      .split 3 [
       .leaf 95,
       .split 3 [
        .leaf 177,
        .leaf 178,
        .leaf 180],
       .leaf 202],
      .split 3 [
       .split 3 [
        .leaf 179,
        .leaf 180,
        .leaf 181],
       .leaf 210,
       .leaf 2],
      .leaf 0,
      .split 3 [
       .leaf 29,
       .leaf 176,
       .leaf 211],
      .leaf 238]]]]]

theorem tree_ok : check hdrs tree 0 1 none = true := by decide +kernel

/-- Every `N ≥ 731` has at most 35 speeds above `N - 36` covering the window. -/
theorem good35 : ∀ N, 731 ≤ N → Good35 N := tree_sound hdrs hdrs_valid tree tree_ok

end LRSpectrumFull.AllM
