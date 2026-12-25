import NumericalSemigroup.Paper28Infra
open NumericalSemigroup NumericalSemigroup.AperyCertificate
open M15

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false

namespace M15

def gensS19 : List ℕ := [19, 21, 22, 29]
def wS19 : List ℕ := [0, 58, 21, 22, 42, 43, 44, 64, 65, 66, 29, 87, 50, 51, 71, 72, 73, 93, 94]
def repsS19 : List (List ℕ) := [[], [29, 29], [21], [22], [21, 21], [21, 22], [22, 22], [21, 21, 22], [21, 22, 22], [22, 22, 22], [29], [], [21, 29], [22, 29], [21, 21, 29], [21, 22, 29], [22, 22, 29], [], []]
def LS19 : List ℕ := [0, 19, 21, 22, 29, 38, 40, 41, 42, 43, 44, 48, 50, 51, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73]
def BS19 : ℕ := 95
def maskS19 : ℕ := 39614024293446047528036335616

def gensT : List ℕ := [12, 14, 16, 19, 20, 22, 29]
def wT : List ℕ := [0, 49, 14, 39, 16, 29, 30, 19, 20, 33, 22, 35]
def repsT : List (List ℕ) := [[], [], [14], [], [16], [29], [14, 16], [19], [20], [14, 19], [22], [16, 19]]
def LT : List ℕ := [0, 12, 14, 16, 19, 20, 22, 24, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36]
def BT : ℕ := 50
def maskT : ℕ := 1125761746468864

def gensSC : List ℕ := [10, 12, 14, 16, 29, 31, 33, 35]
def wSC : List ℕ := [0, 31, 12, 33, 14, 35, 16, 47, 28, 29]
def repsSC : List (List ℕ) := [[], [31], [12], [33], [14], [35], [16], [], [12, 16], [29]]
def LSC : List ℕ := [0, 10, 12, 14, 16, 20, 22, 24, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36]
def BSC : ℕ := 48
def maskSC : ℕ := 281291724423168

def gensSB : List ℕ := [6, 7, 9, 10]
def wSB : List ℕ := [0, 7, 14, 9, 10, 17]
def repsSB : List (List ℕ) := [[], [7], [], [9], [10], []]
def LSB : List ℕ := [0, 6, 7, 9, 10]
def BSB : ℕ := 18
def maskSB : ℕ := 258048

def gensAchild : List ℕ := [3, 10, 14]
def wAchild : List ℕ := [0, 10, 14]
def repsAchild : List (List ℕ) := [[], [10], []]
def LAchild : List ℕ := [0, 3, 6, 9, 10]
def BAchild : ℕ := 15
def maskAchild : ℕ := 12864

def gensSA : List ℕ := [6, 9, 11, 13]
def wSA : List ℕ := [0, 13, 20, 9, 16, 11]
def repsSA : List (List ℕ) := [[], [13], [], [9], [], [11]]
def LSA : List ℕ := [0, 6, 9, 11, 12, 13]
def BSA : ℕ := 21
def maskSA : ℕ := 2002944

def gensBchild : List ℕ := [3, 13, 17]
def wBchild : List ℕ := [0, 13, 17]
def repsBchild : List (List ℕ) := [[], [13], []]
def LBchild : List ℕ := [0, 3, 6, 9, 12, 13]
def BBchild : ℕ := 18
def maskBchild : ℕ := 102976

def gensS1 : List ℕ := [26, 34, 47, 72]
def wS1 : List ℕ := [0, 183, 106, 81, 212, 187, 136, 293, 34, 191, 140, 115, 246, 221, 144, 119, 68, 225, 174, 149, 72, 47, 178, 153, 102, 259]
def repsS1 : List (List ℕ) := [[], [34, 34, 34, 34, 47], [34, 72], [34, 47], [34, 34, 72, 72], [34, 34, 47, 72], [34, 34, 34, 34], [], [34], [47, 72, 72], [34, 34, 72], [34, 34, 47], [34, 34, 34, 72, 72], [34, 34, 34, 47, 72], [72, 72], [47, 72], [34, 34], [34, 47, 72, 72], [34, 34, 34, 72], [34, 34, 34, 47], [72], [47], [34, 72, 72], [34, 47, 72], [34, 34, 34], [34, 34, 47, 72, 72]]
def LS1 : List ℕ := [0, 26, 34, 47, 52, 60, 68, 72, 73, 78, 81, 86, 94, 98, 99, 102, 104, 106, 107, 112, 115, 119, 120, 124, 125, 128, 130, 132, 133, 136, 138, 140, 141, 144, 145, 146, 149, 150, 151, 153, 154, 156, 158, 159, 162, 164, 166, 167, 170, 171, 172, 174, 175, 176, 177, 178, 179, 180, 182, 183, 184, 185, 187, 188, 190, 191, 192, 193, 196, 197, 198, 200, 201, 202, 203, 204, 205, 206, 208, 209, 210, 211, 212, 213, 214, 216, 217, 218, 219, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 234, 235, 236, 237, 238, 239, 240, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266]
def BS1 : ℕ := 294

def gensS2 : List ℕ := [32, 49, 52, 53]
def wS2 : List ℕ := [0, 129, 98, 131, 132, 101, 102, 135, 104, 105, 106, 139, 140, 141, 142, 143, 144, 49, 146, 147, 52, 53, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159]
def repsS2 : List (List ℕ) := [[], [], [49, 49], [], [], [49, 52], [49, 53], [], [52, 52], [52, 53], [53, 53], [], [], [], [], [], [], [49], [], [], [52], [53], [], [], [], [], [], [], [], [], [], []]
def LS2 : List ℕ := [0, 32, 49, 52, 53, 64, 81, 84, 85, 96, 98, 101, 102, 104, 105, 106, 113, 116, 117]
def BS2 : ℕ := 160
def maskS2 : ℕ := 1455659486243668241099012637890226082206193811456

def gensS3 : List ℕ := [405, 481, 482, 486, 506]
def wS3 : List ℕ := [0, 2026, 2027, 2028, 2029, 2030, 2031, 2032, 2033, 2034, 2035, 2036, 2037, 2038, 2039, 2040, 2041, 2042, 2043, 2044, 2045, 2046, 2047, 2048, 2049, 2050, 2051, 2052, 2053, 2054, 2055, 2056, 2057, 2058, 2059, 2060, 2061, 2062, 2063, 2064, 2065, 2066, 2067, 2068, 2069, 2070, 2071, 2072, 2073, 2074, 2075, 2076, 2077, 2078, 2079, 2080, 2081, 2082, 2083, 2084, 2085, 2086, 2087, 2088, 2089, 2090, 2091, 2092, 2093, 2094, 2095, 2096, 2097, 2098, 2099, 2100, 481, 482, 2103, 2104, 2105, 486, 2107, 2108, 2109, 2110, 2111, 2112, 2113, 2114, 2115, 2116, 2117, 2118, 2119, 2120, 2121, 2122, 2123, 2124, 2125, 506, 2127, 2128, 2129, 2130, 2131, 2132, 2133, 2134, 2135, 2136, 2137, 2138, 2139, 2140, 2141, 2142, 2143, 2144, 2145, 2146, 2147, 2148, 2149, 2150, 2151, 2152, 2153, 2154, 2155, 2156, 2157, 2158, 2159, 2160, 2161, 2162, 2163, 2164, 2165, 2166, 2167, 2168, 2169, 2170, 2171, 2172, 2173, 2174, 2175, 2176, 962, 963, 964, 1775, 1776, 967, 968, 1779, 1780, 1781, 972, 1783, 1784, 1785, 1786, 1787, 1788, 1789, 1790, 1791, 1792, 1793, 1794, 1795, 1796, 987, 988, 1799, 1800, 1801, 992, 1803, 1804, 1805, 1806, 1807, 1808, 1809, 1810, 1811, 1812, 1813, 1814, 1815, 1816, 1817, 1818, 1819, 1820, 1821, 1012, 1823, 1824, 1825, 1826, 1827, 1828, 1829, 1830, 1831, 1832, 1833, 1834, 1835, 1836, 1837, 1838, 1839, 1840, 1841, 1842, 1843, 1844, 1845, 1846, 1847, 1443, 1444, 1445, 1446, 1852, 1448, 1449, 1450, 1856, 1857, 1453, 1454, 1860, 1861, 1862, 1458, 1864, 1865, 1866, 1867, 1868, 1869, 1870, 1871, 1872, 1468, 1469, 1470, 1876, 1877, 1473, 1474, 1880, 1881, 1882, 1478, 1884, 1885, 1886, 1887, 1888, 1889, 1890, 1891, 1892, 1893, 1894, 1895, 1896, 1897, 1493, 1494, 1900, 1901, 1902, 1498, 1904, 1905, 1906, 1907, 1908, 1909, 1910, 1911, 1912, 1913, 1914, 1915, 1916, 1917, 1918, 1919, 1920, 1921, 1922, 1518, 1924, 1925, 1926, 1927, 1928, 1929, 1930, 1931, 1932, 1933, 1934, 1935, 1936, 1937, 1938, 1939, 1940, 1941, 1942, 1943, 1944, 1945, 1946, 1947, 1948, 1949, 1950, 1951, 1952, 1953, 1954, 1955, 1956, 1957, 1958, 1959, 1960, 1961, 1962, 1963, 1964, 1965, 1966, 1967, 1968, 1969, 1970, 1971, 1972, 1973, 1974, 1975, 1976, 1977, 1978, 1979, 1980, 1981, 1982, 1983, 1984, 1985, 1986, 1987, 1988, 1989, 1990, 1991, 1992, 1993, 1994, 1995, 1996, 1997, 1998, 1999, 2000, 2001, 2002, 2003, 2004, 2005, 2006, 2007, 2008, 2009, 2010, 2011, 2012, 2013, 2014, 2015, 2016, 2017, 2018, 2019, 2020, 2021, 2022, 2023, 2024]
def repsS3 : List (List ℕ) := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [481], [482], [], [], [], [486], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [506], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [481, 481], [481, 482], [482, 482], [], [], [481, 486], [482, 486], [], [], [], [486, 486], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [481, 506], [482, 506], [], [], [], [486, 506], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [506, 506], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [481, 481, 481], [481, 481, 482], [481, 482, 482], [482, 482, 482], [], [481, 481, 486], [481, 482, 486], [482, 482, 486], [], [], [481, 486, 486], [482, 486, 486], [], [], [], [486, 486, 486], [], [], [], [], [], [], [], [], [], [481, 481, 506], [481, 482, 506], [482, 482, 506], [], [], [481, 486, 506], [482, 486, 506], [], [], [], [486, 486, 506], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [481, 506, 506], [482, 506, 506], [], [], [], [486, 506, 506], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [506, 506, 506], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
def LS3 : List ℕ := [0, 405, 481, 482, 486, 506, 810, 886, 887, 891, 911, 962, 963, 964, 967, 968, 972, 987, 988, 992, 1012, 1215, 1291, 1292, 1296, 1316, 1367, 1368, 1369, 1372, 1373, 1377, 1392, 1393, 1397, 1417, 1443, 1444, 1445, 1446, 1448, 1449, 1450, 1453, 1454, 1458, 1468, 1469, 1470, 1473, 1474, 1478, 1493, 1494, 1498, 1518, 1620, 1696, 1697, 1701, 1721]
def BS3 : ℕ := 2177
def maskS3 : ℕ := 9767225951062606702870674127346171649838275294803975281610640930886766745801617550540472454033606910294700339568074437011725032993457301696981151766243220460440192700497259658871478772281248264512844962848593624244197618295351827939721587002204109835591965246026922793049501921367439176281355797625999406994057685157959875732014559737065783058590537356299398511503123085688185917571741655079320044140562553717966093058885575919236548417609948309828796132577488365404735859773146421481735062082775266189224109035991548572005400889412853656574411441190502204120930698096688505137375265478736179451852164696554999864707746281105080447095799808

def gensS9 : List ℕ := [61, 86, 87]
def wS9 : List ℕ := [0, 550, 551, 430, 431, 432, 433, 434, 435, 558, 559, 560, 561, 562, 258, 259, 260, 261, 567, 568, 569, 570, 571, 572, 573, 86, 87, 576, 516, 517, 518, 519, 520, 521, 522, 584, 585, 586, 587, 344, 345, 346, 347, 348, 593, 594, 595, 596, 597, 598, 172, 173, 174, 602, 603, 604, 605, 606, 607, 608, 609]
def repsS9 : List (List ℕ) := [[], [], [], [86, 86, 86, 86, 86], [86, 86, 86, 86, 87], [86, 86, 86, 87, 87], [86, 86, 87, 87, 87], [86, 87, 87, 87, 87], [87, 87, 87, 87, 87], [], [], [], [], [], [86, 86, 86], [86, 86, 87], [86, 87, 87], [87, 87, 87], [], [], [], [], [], [], [], [86], [87], [], [86, 86, 86, 86, 86, 86], [86, 86, 86, 86, 86, 87], [86, 86, 86, 86, 87, 87], [86, 86, 86, 87, 87, 87], [86, 86, 87, 87, 87, 87], [86, 87, 87, 87, 87, 87], [87, 87, 87, 87, 87, 87], [], [], [], [], [86, 86, 86, 86], [86, 86, 86, 87], [86, 86, 87, 87], [86, 87, 87, 87], [87, 87, 87, 87], [], [], [], [], [], [], [86, 86], [86, 87], [87, 87], [], [], [], [], [], [], [], []]
def LS9 : List ℕ := [0, 61, 86, 87, 122, 147, 148, 172, 173, 174, 183, 208, 209, 233, 234, 235, 244, 258, 259, 260, 261, 269, 270, 294, 295, 296, 305, 319, 320, 321, 322, 330, 331, 344, 345, 346, 347, 348, 355, 356, 357, 366, 380, 381, 382, 383, 391, 392, 405, 406, 407, 408, 409, 416, 417, 418, 427, 430, 431, 432, 433, 434, 435, 441, 442, 443, 444, 452, 453, 466, 467, 468, 469, 470, 477, 478, 479, 488, 491, 492, 493, 494, 495, 496, 502, 503, 504, 505, 513, 514, 516, 517, 518, 519, 520, 521, 522, 527, 528, 529, 530, 531, 538, 539, 540]
def BS9 : ℕ := 610
def maskS9 : ℕ := 4247060652782627323320757651798611578989436068027626460586557728475321193384810039935131817492602603412766778604549053045407317735658795859712468443561583653314154154271451830315646976


/-! ### Certificate for S19 -/

def NSS19 : NS := ofGenerators 19 (by decide) (by decide) gensS19 (by decide) (by decide) 76 (by decide) (by decide)

lemma S19_ht : IsAperyTable NSS19 (fun r => wS19.getD r 0) := by
  have hc : checkApery 19 gensS19 76 wS19 repsS19 = true := by decide
  exact checkApery_sound 19 (by decide) (by decide) gensS19 (by decide) (by decide) 76 (by decide) (by decide) wS19 repsS19 hc

lemma S19_mult : NSS19.mult = 19 :=
  mult_ofGenerators 19 (by decide) (by decide) gensS19 (by decide) (by decide) 76 (by decide) (by decide)

lemma S19_c : NSS19.conductor = 76 := by
  rw [conductor_eq_table_sup S19_ht, S19_mult]
  decide

lemma S19_q : NSS19.q = 4 := by
  rw [NS.q, S19_c, S19_mult]

lemma S19_rho : NSS19.rho = 0 := by
  rw [NS.rho, S19_q, S19_mult, S19_c]

lemma S19_Lcard : NSS19.L.card = 30 := by
  rw [L_card_eq_table S19_ht, S19_mult, S19_c]
  decide

lemma S19_Lsub : ∀ x ∈ LS19, x < 76 ∧ memWB wS19 19 x = true := by
  have h : LS19.all (fun x => decide (x < 76) && memWB wS19 19 x) = true := by decide
  rw [List.all_eq_true] at h
  intro x hx
  have hx' := h x hx
  simpa [Bool.and_eq_true] using hx'

lemma S19_Llist : LS19.toFinset = NSS19.L := by
  apply L_eq_list_of_card S19_ht S19_mult S19_c LS19 (by decide) S19_Lsub
  exact S19_Lcard.symm
lemma S19_mask_eq : maskS19 = sumMaskBounded (76 + 19) LS19 := by decide

lemma S19_n : NSS19.Pleft.card = 4 := by
  rw [Pleft_card_eq_bits S19_ht S19_mult S19_c LS19 (by decide) S19_Lsub S19_Llist (B := 76 + 19) (by decide)]
  rw [← S19_mask_eq]
  decide

lemma S19_dq : NSS19.dq = 19 := by
  rw [dq_eq_mask_count S19_ht S19_mult S19_c LS19 (by decide) S19_Lsub S19_Llist]
  rw [← S19_mask_eq]
  decide

lemma S19_pq : NSS19.p NSS19.q = 0 := by
  have h := NS.p_q_add_dq NSS19
  rw [S19_mult, S19_dq] at h
  omega

lemma S19_e : NSS19.embeddingDim = 4 := by
  rw [NS.embeddingDim_eq_Pleft_add_pq, S19_n, S19_pq]

lemma S19_W0 : NSS19.W0 = 44 := by
  unfold NS.W0
  rw [S19_n, S19_Lcard, S19_q, S19_dq, S19_rho]
  norm_num

lemma S19_W : NSS19.W = 44 := by
  rw [NS.wilf_eq_pq_add_W0, S19_pq, S19_Lcard, S19_q, S19_W0]
  norm_num

/-! ### Certificate for T -/

def NST : NS := ofGenerators 12 (by decide) (by decide) gensT (by decide) (by decide) 38 (by decide) (by decide)

lemma T_ht : IsAperyTable NST (fun r => wT.getD r 0) := by
  have hc : checkApery 12 gensT 38 wT repsT = true := by decide
  exact checkApery_sound 12 (by decide) (by decide) gensT (by decide) (by decide) 38 (by decide) (by decide) wT repsT hc

lemma T_mult : NST.mult = 12 :=
  mult_ofGenerators 12 (by decide) (by decide) gensT (by decide) (by decide) 38 (by decide) (by decide)

lemma T_c : NST.conductor = 38 := by
  rw [conductor_eq_table_sup T_ht, T_mult]
  decide

lemma T_q : NST.q = 4 := by
  rw [NS.q, T_c, T_mult]

lemma T_rho : NST.rho = 10 := by
  rw [NS.rho, T_q, T_mult, T_c]

lemma T_Lcard : NST.L.card = 18 := by
  rw [L_card_eq_table T_ht, T_mult, T_c]
  decide

lemma T_Lsub : ∀ x ∈ LT, x < 38 ∧ memWB wT 12 x = true := by
  have h : LT.all (fun x => decide (x < 38) && memWB wT 12 x) = true := by decide
  rw [List.all_eq_true] at h
  intro x hx
  have hx' := h x hx
  simpa [Bool.and_eq_true] using hx'

lemma T_Llist : LT.toFinset = NST.L := by
  apply L_eq_list_of_card T_ht T_mult T_c LT (by decide) T_Lsub
  exact T_Lcard.symm
lemma T_mask_eq : maskT = sumMaskBounded (38 + 12) LT := by decide

lemma T_n : NST.Pleft.card = 7 := by
  rw [Pleft_card_eq_bits T_ht T_mult T_c LT (by decide) T_Lsub T_Llist (B := 38 + 12) (by decide)]
  rw [← T_mask_eq]
  decide

lemma T_dq : NST.dq = 12 := by
  rw [dq_eq_mask_count T_ht T_mult T_c LT (by decide) T_Lsub T_Llist]
  rw [← T_mask_eq]
  decide

lemma T_pq : NST.p NST.q = 0 := by
  have h := NS.p_q_add_dq NST
  rw [T_mult, T_dq] at h
  omega

lemma T_e : NST.embeddingDim = 7 := by
  rw [NS.embeddingDim_eq_Pleft_add_pq, T_n, T_pq]

lemma T_W0 : NST.W0 = 88 := by
  unfold NS.W0
  rw [T_n, T_Lcard, T_q, T_dq, T_rho]
  norm_num

lemma T_W : NST.W = 88 := by
  rw [NS.wilf_eq_pq_add_W0, T_pq, T_Lcard, T_q, T_W0]
  norm_num

/-! ### Certificate for SC -/

def NSSC : NS := ofGenerators 10 (by decide) (by decide) gensSC (by decide) (by decide) 38 (by decide) (by decide)

lemma SC_ht : IsAperyTable NSSC (fun r => wSC.getD r 0) := by
  have hc : checkApery 10 gensSC 38 wSC repsSC = true := by decide
  exact checkApery_sound 10 (by decide) (by decide) gensSC (by decide) (by decide) 38 (by decide) (by decide) wSC repsSC hc

lemma SC_mult : NSSC.mult = 10 :=
  mult_ofGenerators 10 (by decide) (by decide) gensSC (by decide) (by decide) 38 (by decide) (by decide)

lemma SC_c : NSSC.conductor = 38 := by
  rw [conductor_eq_table_sup SC_ht, SC_mult]
  decide

lemma SC_q : NSSC.q = 4 := by
  rw [NS.q, SC_c, SC_mult]

lemma SC_rho : NSSC.rho = 2 := by
  rw [NS.rho, SC_q, SC_mult, SC_c]

lemma SC_Lcard : NSSC.L.card = 18 := by
  rw [L_card_eq_table SC_ht, SC_mult, SC_c]
  decide

lemma SC_Lsub : ∀ x ∈ LSC, x < 38 ∧ memWB wSC 10 x = true := by
  have h : LSC.all (fun x => decide (x < 38) && memWB wSC 10 x) = true := by decide
  rw [List.all_eq_true] at h
  intro x hx
  have hx' := h x hx
  simpa [Bool.and_eq_true] using hx'

lemma SC_Llist : LSC.toFinset = NSSC.L := by
  apply L_eq_list_of_card SC_ht SC_mult SC_c LSC (by decide) SC_Lsub
  exact SC_Lcard.symm
lemma SC_mask_eq : maskSC = sumMaskBounded (38 + 10) LSC := by decide

lemma SC_n : NSSC.Pleft.card = 8 := by
  rw [Pleft_card_eq_bits SC_ht SC_mult SC_c LSC (by decide) SC_Lsub SC_Llist (B := 38 + 10) (by decide)]
  rw [← SC_mask_eq]
  decide

lemma SC_dq : NSSC.dq = 10 := by
  rw [dq_eq_mask_count SC_ht SC_mult SC_c LSC (by decide) SC_Lsub SC_Llist]
  rw [← SC_mask_eq]
  decide

lemma SC_pq : NSSC.p NSSC.q = 0 := by
  have h := NS.p_q_add_dq NSSC
  rw [SC_mult, SC_dq] at h
  omega

lemma SC_e : NSSC.embeddingDim = 8 := by
  rw [NS.embeddingDim_eq_Pleft_add_pq, SC_n, SC_pq]

lemma SC_W0 : NSSC.W0 = 106 := by
  unfold NS.W0
  rw [SC_n, SC_Lcard, SC_q, SC_dq, SC_rho]
  norm_num

lemma SC_W : NSSC.W = 106 := by
  rw [NS.wilf_eq_pq_add_W0, SC_pq, SC_Lcard, SC_q, SC_W0]
  norm_num

/-! ### Certificate for SB -/

def NSSB : NS := ofGenerators 6 (by decide) (by decide) gensSB (by decide) (by decide) 12 (by decide) (by decide)

lemma SB_ht : IsAperyTable NSSB (fun r => wSB.getD r 0) := by
  have hc : checkApery 6 gensSB 12 wSB repsSB = true := by decide
  exact checkApery_sound 6 (by decide) (by decide) gensSB (by decide) (by decide) 12 (by decide) (by decide) wSB repsSB hc

lemma SB_mult : NSSB.mult = 6 :=
  mult_ofGenerators 6 (by decide) (by decide) gensSB (by decide) (by decide) 12 (by decide) (by decide)

lemma SB_c : NSSB.conductor = 12 := by
  rw [conductor_eq_table_sup SB_ht, SB_mult]
  decide

lemma SB_q : NSSB.q = 2 := by
  rw [NS.q, SB_c, SB_mult]

lemma SB_rho : NSSB.rho = 0 := by
  rw [NS.rho, SB_q, SB_mult, SB_c]

lemma SB_Lcard : NSSB.L.card = 5 := by
  rw [L_card_eq_table SB_ht, SB_mult, SB_c]
  decide

lemma SB_Lsub : ∀ x ∈ LSB, x < 12 ∧ memWB wSB 6 x = true := by
  have h : LSB.all (fun x => decide (x < 12) && memWB wSB 6 x) = true := by decide
  rw [List.all_eq_true] at h
  intro x hx
  have hx' := h x hx
  simpa [Bool.and_eq_true] using hx'

lemma SB_Llist : LSB.toFinset = NSSB.L := by
  apply L_eq_list_of_card SB_ht SB_mult SB_c LSB (by decide) SB_Lsub
  exact SB_Lcard.symm
lemma SB_mask_eq : maskSB = sumMaskBounded (12 + 6) LSB := by decide

lemma SB_n : NSSB.Pleft.card = 4 := by
  rw [Pleft_card_eq_bits SB_ht SB_mult SB_c LSB (by decide) SB_Lsub SB_Llist (B := 12 + 6) (by decide)]
  rw [← SB_mask_eq]
  decide

lemma SB_dq : NSSB.dq = 6 := by
  rw [dq_eq_mask_count SB_ht SB_mult SB_c LSB (by decide) SB_Lsub SB_Llist]
  rw [← SB_mask_eq]
  decide

lemma SB_pq : NSSB.p NSSB.q = 0 := by
  have h := NS.p_q_add_dq NSSB
  rw [SB_mult, SB_dq] at h
  omega

lemma SB_e : NSSB.embeddingDim = 4 := by
  rw [NS.embeddingDim_eq_Pleft_add_pq, SB_n, SB_pq]

lemma SB_W0 : NSSB.W0 = 8 := by
  unfold NS.W0
  rw [SB_n, SB_Lcard, SB_q, SB_dq, SB_rho]
  norm_num

lemma SB_W : NSSB.W = 8 := by
  rw [NS.wilf_eq_pq_add_W0, SB_pq, SB_Lcard, SB_q, SB_W0]
  norm_num

/-! ### Certificate for Achild -/

def NSAchild : NS := ofGenerators 3 (by decide) (by decide) gensAchild (by decide) (by decide) 12 (by decide) (by decide)

lemma Achild_ht : IsAperyTable NSAchild (fun r => wAchild.getD r 0) := by
  have hc : checkApery 3 gensAchild 12 wAchild repsAchild = true := by decide
  exact checkApery_sound 3 (by decide) (by decide) gensAchild (by decide) (by decide) 12 (by decide) (by decide) wAchild repsAchild hc

lemma Achild_mult : NSAchild.mult = 3 :=
  mult_ofGenerators 3 (by decide) (by decide) gensAchild (by decide) (by decide) 12 (by decide) (by decide)

lemma Achild_c : NSAchild.conductor = 12 := by
  rw [conductor_eq_table_sup Achild_ht, Achild_mult]
  decide

lemma Achild_q : NSAchild.q = 4 := by
  rw [NS.q, Achild_c, Achild_mult]

lemma Achild_rho : NSAchild.rho = 0 := by
  rw [NS.rho, Achild_q, Achild_mult, Achild_c]

lemma Achild_Lcard : NSAchild.L.card = 5 := by
  rw [L_card_eq_table Achild_ht, Achild_mult, Achild_c]
  decide

lemma Achild_Lsub : ∀ x ∈ LAchild, x < 12 ∧ memWB wAchild 3 x = true := by
  have h : LAchild.all (fun x => decide (x < 12) && memWB wAchild 3 x) = true := by decide
  rw [List.all_eq_true] at h
  intro x hx
  have hx' := h x hx
  simpa [Bool.and_eq_true] using hx'

lemma Achild_Llist : LAchild.toFinset = NSAchild.L := by
  apply L_eq_list_of_card Achild_ht Achild_mult Achild_c LAchild (by decide) Achild_Lsub
  exact Achild_Lcard.symm
lemma Achild_mask_eq : maskAchild = sumMaskBounded (12 + 3) LAchild := by decide

lemma Achild_n : NSAchild.Pleft.card = 2 := by
  rw [Pleft_card_eq_bits Achild_ht Achild_mult Achild_c LAchild (by decide) Achild_Lsub Achild_Llist (B := 12 + 3) (by decide)]
  rw [← Achild_mask_eq]
  decide

lemma Achild_dq : NSAchild.dq = 2 := by
  rw [dq_eq_mask_count Achild_ht Achild_mult Achild_c LAchild (by decide) Achild_Lsub Achild_Llist]
  rw [← Achild_mask_eq]
  decide

lemma Achild_pq : NSAchild.p NSAchild.q = 1 := by
  have h := NS.p_q_add_dq NSAchild
  rw [Achild_mult, Achild_dq] at h
  omega

lemma Achild_e : NSAchild.embeddingDim = 3 := by
  rw [NS.embeddingDim_eq_Pleft_add_pq, Achild_n, Achild_pq]

lemma Achild_W0 : NSAchild.W0 = 2 := by
  unfold NS.W0
  rw [Achild_n, Achild_Lcard, Achild_q, Achild_dq, Achild_rho]
  norm_num

lemma Achild_W : NSAchild.W = 3 := by
  rw [NS.wilf_eq_pq_add_W0, Achild_pq, Achild_Lcard, Achild_q, Achild_W0]
  norm_num

/-! ### Certificate for SA -/

def NSSA : NS := ofGenerators 6 (by decide) (by decide) gensSA (by decide) (by decide) 15 (by decide) (by decide)

lemma SA_ht : IsAperyTable NSSA (fun r => wSA.getD r 0) := by
  have hc : checkApery 6 gensSA 15 wSA repsSA = true := by decide
  exact checkApery_sound 6 (by decide) (by decide) gensSA (by decide) (by decide) 15 (by decide) (by decide) wSA repsSA hc

lemma SA_mult : NSSA.mult = 6 :=
  mult_ofGenerators 6 (by decide) (by decide) gensSA (by decide) (by decide) 15 (by decide) (by decide)

lemma SA_c : NSSA.conductor = 15 := by
  rw [conductor_eq_table_sup SA_ht, SA_mult]
  decide

lemma SA_q : NSSA.q = 3 := by
  rw [NS.q, SA_c, SA_mult]

lemma SA_rho : NSSA.rho = 3 := by
  rw [NS.rho, SA_q, SA_mult, SA_c]

lemma SA_Lcard : NSSA.L.card = 6 := by
  rw [L_card_eq_table SA_ht, SA_mult, SA_c]
  decide

lemma SA_Lsub : ∀ x ∈ LSA, x < 15 ∧ memWB wSA 6 x = true := by
  have h : LSA.all (fun x => decide (x < 15) && memWB wSA 6 x) = true := by decide
  rw [List.all_eq_true] at h
  intro x hx
  have hx' := h x hx
  simpa [Bool.and_eq_true] using hx'

lemma SA_Llist : LSA.toFinset = NSSA.L := by
  apply L_eq_list_of_card SA_ht SA_mult SA_c LSA (by decide) SA_Lsub
  exact SA_Lcard.symm
lemma SA_mask_eq : maskSA = sumMaskBounded (15 + 6) LSA := by decide

lemma SA_n : NSSA.Pleft.card = 4 := by
  rw [Pleft_card_eq_bits SA_ht SA_mult SA_c LSA (by decide) SA_Lsub SA_Llist (B := 15 + 6) (by decide)]
  rw [← SA_mask_eq]
  decide

lemma SA_dq : NSSA.dq = 5 := by
  rw [dq_eq_mask_count SA_ht SA_mult SA_c LSA (by decide) SA_Lsub SA_Llist]
  rw [← SA_mask_eq]
  decide

lemma SA_pq : NSSA.p NSSA.q = 1 := by
  have h := NS.p_q_add_dq NSSA
  rw [SA_mult, SA_dq] at h
  omega

lemma SA_e : NSSA.embeddingDim = 5 := by
  rw [NS.embeddingDim_eq_Pleft_add_pq, SA_n, SA_pq]

lemma SA_W0 : NSSA.W0 = 12 := by
  unfold NS.W0
  rw [SA_n, SA_Lcard, SA_q, SA_dq, SA_rho]
  norm_num

lemma SA_W : NSSA.W = 15 := by
  rw [NS.wilf_eq_pq_add_W0, SA_pq, SA_Lcard, SA_q, SA_W0]
  norm_num

/-! ### Certificate for Bchild -/

def NSBchild : NS := ofGenerators 3 (by decide) (by decide) gensBchild (by decide) (by decide) 15 (by decide) (by decide)

lemma Bchild_ht : IsAperyTable NSBchild (fun r => wBchild.getD r 0) := by
  have hc : checkApery 3 gensBchild 15 wBchild repsBchild = true := by decide
  exact checkApery_sound 3 (by decide) (by decide) gensBchild (by decide) (by decide) 15 (by decide) (by decide) wBchild repsBchild hc

lemma Bchild_mult : NSBchild.mult = 3 :=
  mult_ofGenerators 3 (by decide) (by decide) gensBchild (by decide) (by decide) 15 (by decide) (by decide)

lemma Bchild_c : NSBchild.conductor = 15 := by
  rw [conductor_eq_table_sup Bchild_ht, Bchild_mult]
  decide

lemma Bchild_q : NSBchild.q = 5 := by
  rw [NS.q, Bchild_c, Bchild_mult]

lemma Bchild_rho : NSBchild.rho = 0 := by
  rw [NS.rho, Bchild_q, Bchild_mult, Bchild_c]

lemma Bchild_Lcard : NSBchild.L.card = 6 := by
  rw [L_card_eq_table Bchild_ht, Bchild_mult, Bchild_c]
  decide

lemma Bchild_Lsub : ∀ x ∈ LBchild, x < 15 ∧ memWB wBchild 3 x = true := by
  have h : LBchild.all (fun x => decide (x < 15) && memWB wBchild 3 x) = true := by decide
  rw [List.all_eq_true] at h
  intro x hx
  have hx' := h x hx
  simpa [Bool.and_eq_true] using hx'

lemma Bchild_Llist : LBchild.toFinset = NSBchild.L := by
  apply L_eq_list_of_card Bchild_ht Bchild_mult Bchild_c LBchild (by decide) Bchild_Lsub
  exact Bchild_Lcard.symm
lemma Bchild_mask_eq : maskBchild = sumMaskBounded (15 + 3) LBchild := by decide

lemma Bchild_n : NSBchild.Pleft.card = 2 := by
  rw [Pleft_card_eq_bits Bchild_ht Bchild_mult Bchild_c LBchild (by decide) Bchild_Lsub Bchild_Llist (B := 15 + 3) (by decide)]
  rw [← Bchild_mask_eq]
  decide

lemma Bchild_dq : NSBchild.dq = 2 := by
  rw [dq_eq_mask_count Bchild_ht Bchild_mult Bchild_c LBchild (by decide) Bchild_Lsub Bchild_Llist]
  rw [← Bchild_mask_eq]
  decide

lemma Bchild_pq : NSBchild.p NSBchild.q = 1 := by
  have h := NS.p_q_add_dq NSBchild
  rw [Bchild_mult, Bchild_dq] at h
  omega

lemma Bchild_e : NSBchild.embeddingDim = 3 := by
  rw [NS.embeddingDim_eq_Pleft_add_pq, Bchild_n, Bchild_pq]

lemma Bchild_W0 : NSBchild.W0 = 2 := by
  unfold NS.W0
  rw [Bchild_n, Bchild_Lcard, Bchild_q, Bchild_dq, Bchild_rho]
  norm_num

lemma Bchild_W : NSBchild.W = 3 := by
  rw [NS.wilf_eq_pq_add_W0, Bchild_pq, Bchild_Lcard, Bchild_q, Bchild_W0]
  norm_num

/-! ### Certificate for S1 -/

def NSS1 : NS := ofGenerators 26 (by decide) (by decide) gensS1 (by decide) (by decide) 268 (by decide) (by decide)

lemma S1_ht : IsAperyTable NSS1 (fun r => wS1.getD r 0) := by
  have hc : checkApery 26 gensS1 268 wS1 repsS1 = true := by decide
  exact checkApery_sound 26 (by decide) (by decide) gensS1 (by decide) (by decide) 268 (by decide) (by decide) wS1 repsS1 hc

lemma S1_mult : NSS1.mult = 26 :=
  mult_ofGenerators 26 (by decide) (by decide) gensS1 (by decide) (by decide) 268 (by decide) (by decide)

lemma S1_c : NSS1.conductor = 268 := by
  rw [conductor_eq_table_sup S1_ht, S1_mult]
  decide

lemma S1_q : NSS1.q = 11 := by
  rw [NS.q, S1_c, S1_mult]

lemma S1_rho : NSS1.rho = 18 := by
  rw [NS.rho, S1_q, S1_mult, S1_c]

lemma S1_Lcard : NSS1.L.card = 133 := by
  rw [L_card_eq_table S1_ht, S1_mult, S1_c]
  decide

lemma S1_Lsub : ∀ x ∈ LS1, x < 268 ∧ memWB wS1 26 x = true := by
  have h : LS1.all (fun x => decide (x < 268) && memWB wS1 26 x) = true := by decide
  rw [List.all_eq_true] at h
  intro x hx
  have hx' := h x hx
  simpa [Bool.and_eq_true] using hx'

lemma S1_Llist : LS1.toFinset = NSS1.L := by
  apply L_eq_list_of_card S1_ht S1_mult S1_c LS1 (by decide) S1_Lsub
  exact S1_Lcard.symm
/-! ### Certificate for S2 -/

def NSS2 : NS := ofGenerators 32 (by decide) (by decide) gensS2 (by decide) (by decide) 128 (by decide) (by decide)

lemma S2_ht : IsAperyTable NSS2 (fun r => wS2.getD r 0) := by
  have hc : checkApery 32 gensS2 128 wS2 repsS2 = true := by decide
  exact checkApery_sound 32 (by decide) (by decide) gensS2 (by decide) (by decide) 128 (by decide) (by decide) wS2 repsS2 hc

lemma S2_mult : NSS2.mult = 32 :=
  mult_ofGenerators 32 (by decide) (by decide) gensS2 (by decide) (by decide) 128 (by decide) (by decide)

lemma S2_c : NSS2.conductor = 128 := by
  rw [conductor_eq_table_sup S2_ht, S2_mult]
  decide

lemma S2_q : NSS2.q = 4 := by
  rw [NS.q, S2_c, S2_mult]

lemma S2_rho : NSS2.rho = 0 := by
  rw [NS.rho, S2_q, S2_mult, S2_c]

lemma S2_Lcard : NSS2.L.card = 19 := by
  rw [L_card_eq_table S2_ht, S2_mult, S2_c]
  decide

lemma S2_Lsub : ∀ x ∈ LS2, x < 128 ∧ memWB wS2 32 x = true := by
  have h : LS2.all (fun x => decide (x < 128) && memWB wS2 32 x) = true := by decide
  rw [List.all_eq_true] at h
  intro x hx
  have hx' := h x hx
  simpa [Bool.and_eq_true] using hx'

lemma S2_Llist : LS2.toFinset = NSS2.L := by
  apply L_eq_list_of_card S2_ht S2_mult S2_c LS2 (by decide) S2_Lsub
  exact S2_Lcard.symm
lemma S2_mask_eq : maskS2 = sumMaskBounded (128 + 32) LS2 := by decide

lemma S2_n : NSS2.Pleft.card = 4 := by
  rw [Pleft_card_eq_bits S2_ht S2_mult S2_c LS2 (by decide) S2_Lsub S2_Llist (B := 128 + 32) (by decide)]
  rw [← S2_mask_eq]
  decide

lemma S2_dq : NSS2.dq = 20 := by
  rw [dq_eq_mask_count S2_ht S2_mult S2_c LS2 (by decide) S2_Lsub S2_Llist]
  rw [← S2_mask_eq]
  decide

lemma S2_pq : NSS2.p NSS2.q = 12 := by
  have h := NS.p_q_add_dq NSS2
  rw [S2_mult, S2_dq] at h
  omega

lemma S2_e : NSS2.embeddingDim = 16 := by
  rw [NS.embeddingDim_eq_Pleft_add_pq, S2_n, S2_pq]

lemma S2_W0 : NSS2.W0 = -4 := by
  unfold NS.W0
  rw [S2_n, S2_Lcard, S2_q, S2_dq, S2_rho]
  norm_num

lemma S2_W : NSS2.W = 176 := by
  rw [NS.wilf_eq_pq_add_W0, S2_pq, S2_Lcard, S2_q, S2_W0]
  norm_num

/-! ### Certificate for S3 -/

def NSS3 : NS := ofGenerators 405 (by decide) (by decide) gensS3 (by decide) (by decide) 1772 (by decide) (by decide)

lemma S3_ht : IsAperyTable NSS3 (fun r => wS3.getD r 0) := by
  have hc : checkApery 405 gensS3 1772 wS3 repsS3 = true := by decide
  exact checkApery_sound 405 (by decide) (by decide) gensS3 (by decide) (by decide) 1772 (by decide) (by decide) wS3 repsS3 hc

lemma S3_mult : NSS3.mult = 405 :=
  mult_ofGenerators 405 (by decide) (by decide) gensS3 (by decide) (by decide) 1772 (by decide) (by decide)

lemma S3_c : NSS3.conductor = 1772 := by
  rw [conductor_eq_table_sup S3_ht, S3_mult]
  decide

lemma S3_q : NSS3.q = 5 := by
  rw [NS.q, S3_c, S3_mult]

lemma S3_rho : NSS3.rho = 253 := by
  rw [NS.rho, S3_q, S3_mult, S3_c]

lemma S3_Lcard : NSS3.L.card = 61 := by
  rw [L_card_eq_table S3_ht, S3_mult, S3_c]
  decide

lemma S3_Lsub : ∀ x ∈ LS3, x < 1772 ∧ memWB wS3 405 x = true := by
  have h : LS3.all (fun x => decide (x < 1772) && memWB wS3 405 x) = true := by decide
  rw [List.all_eq_true] at h
  intro x hx
  have hx' := h x hx
  simpa [Bool.and_eq_true] using hx'

lemma S3_Llist : LS3.toFinset = NSS3.L := by
  apply L_eq_list_of_card S3_ht S3_mult S3_c LS3 (by decide) S3_Lsub
  exact S3_Lcard.symm
lemma S3_mask_eq : maskS3 = sumMaskBounded (1772 + 405) LS3 := by decide

lemma S3_n : NSS3.Pleft.card = 5 := by
  rw [Pleft_card_eq_bits S3_ht S3_mult S3_c LS3 (by decide) S3_Lsub S3_Llist (B := 1772 + 405) (by decide)]
  rw [← S3_mask_eq]
  decide

lemma S3_dq : NSS3.dq = 70 := by
  rw [dq_eq_mask_count S3_ht S3_mult S3_c LS3 (by decide) S3_Lsub S3_Llist]
  rw [← S3_mask_eq]
  decide

lemma S3_pq : NSS3.p NSS3.q = 335 := by
  have h := NS.p_q_add_dq NSS3
  rw [S3_mult, S3_dq] at h
  omega

lemma S3_e : NSS3.embeddingDim = 340 := by
  rw [NS.embeddingDim_eq_Pleft_add_pq, S3_n, S3_pq]

lemma S3_W0 : NSS3.W0 = 208 := by
  unfold NS.W0
  rw [S3_n, S3_Lcard, S3_q, S3_dq, S3_rho]
  norm_num

lemma S3_W : NSS3.W = 18968 := by
  rw [NS.wilf_eq_pq_add_W0, S3_pq, S3_Lcard, S3_q, S3_W0]
  norm_num

/-! ### Certificate for S9 -/

def NSS9 : NS := ofGenerators 61 (by decide) (by decide) gensS9 (by decide) (by decide) 549 (by decide) (by decide)

lemma S9_ht : IsAperyTable NSS9 (fun r => wS9.getD r 0) := by
  have hc : checkApery 61 gensS9 549 wS9 repsS9 = true := by decide
  exact checkApery_sound 61 (by decide) (by decide) gensS9 (by decide) (by decide) 549 (by decide) (by decide) wS9 repsS9 hc

lemma S9_mult : NSS9.mult = 61 :=
  mult_ofGenerators 61 (by decide) (by decide) gensS9 (by decide) (by decide) 549 (by decide) (by decide)

lemma S9_c : NSS9.conductor = 549 := by
  rw [conductor_eq_table_sup S9_ht, S9_mult]
  decide

lemma S9_q : NSS9.q = 9 := by
  rw [NS.q, S9_c, S9_mult]

lemma S9_rho : NSS9.rho = 0 := by
  rw [NS.rho, S9_q, S9_mult, S9_c]

lemma S9_Lcard : NSS9.L.card = 105 := by
  rw [L_card_eq_table S9_ht, S9_mult, S9_c]
  decide

lemma S9_Lsub : ∀ x ∈ LS9, x < 549 ∧ memWB wS9 61 x = true := by
  have h : LS9.all (fun x => decide (x < 549) && memWB wS9 61 x) = true := by decide
  rw [List.all_eq_true] at h
  intro x hx
  have hx' := h x hx
  simpa [Bool.and_eq_true] using hx'

lemma S9_Llist : LS9.toFinset = NSS9.L := by
  apply L_eq_list_of_card S9_ht S9_mult S9_c LS9 (by decide) S9_Lsub
  exact S9_Lcard.symm
lemma S9_mask_eq : maskS9 = sumMaskBounded (549 + 61) LS9 := by decide

lemma S9_n : NSS9.Pleft.card = 3 := by
  rw [Pleft_card_eq_bits S9_ht S9_mult S9_c LS9 (by decide) S9_Lsub S9_Llist (B := 549 + 61) (by decide)]
  rw [← S9_mask_eq]
  decide

lemma S9_dq : NSS9.dq = 36 := by
  rw [dq_eq_mask_count S9_ht S9_mult S9_c LS9 (by decide) S9_Lsub S9_Llist]
  rw [← S9_mask_eq]
  decide

lemma S9_pq : NSS9.p NSS9.q = 25 := by
  have h := NS.p_q_add_dq NSS9
  rw [S9_mult, S9_dq] at h
  omega

lemma S9_e : NSS9.embeddingDim = 28 := by
  rw [NS.embeddingDim_eq_Pleft_add_pq, S9_n, S9_pq]

lemma S9_W0 : NSS9.W0 = -9 := by
  unfold NS.W0
  rw [S9_n, S9_Lcard, S9_q, S9_dq, S9_rho]
  norm_num

lemma S9_W : NSS9.W = 2391 := by
  rw [NS.wilf_eq_pq_add_W0, S9_pq, S9_Lcard, S9_q, S9_W0]
  norm_num


end M15
