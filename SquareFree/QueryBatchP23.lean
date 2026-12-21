module

public import SquareFree.QueryBatchPass
public import SquareFree.Store

@[expose] public section

namespace SquareFreeLists.QueryBatch
open Bank
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
set_option Elab.async false

private theorem piece1919_0_0 : part store 1919 0 0 142 = true := by decide +kernel
private theorem piece1919_0_142 : part store 1919 0 142 142 = true := by decide +kernel
private theorem piece1919_0_284 : part store 1919 0 284 142 = true := by decide +kernel
private theorem piece1919_0_426 : rest store 1919 0 426 = true := by decide +kernel
private theorem piece1919_1_0 : part store 1919 1 0 142 = true := by decide +kernel
private theorem piece1919_1_142 : part store 1919 1 142 142 = true := by decide +kernel
private theorem piece1919_1_284 : part store 1919 1 284 142 = true := by decide +kernel
private theorem piece1919_1_426 : rest store 1919 1 426 = true := by decide +kernel
private theorem frame1919 : portion store 1919 1 := (portion.one (i:=1919) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=142) piece1919_0_0
(rest.prepend (a:=142) (n:=142) piece1919_0_142
(rest.prepend (a:=284) (n:=142) piece1919_0_284
piece1919_0_426))))
(tailChecks.one (rest.prepend (a:=0) (n:=142) piece1919_1_0
(rest.prepend (a:=142) (n:=142) piece1919_1_142
(rest.prepend (a:=284) (n:=142) piece1919_1_284
piece1919_1_426))))) (by decide +kernel))
private theorem piece1920_0_0 : part store 1920 0 0 152 = true := by decide +kernel
private theorem piece1920_0_152 : rest store 1920 0 152 = true := by decide +kernel
private theorem piece1920_1_0 : part store 1920 1 0 152 = true := by decide +kernel
private theorem piece1920_1_152 : rest store 1920 1 152 = true := by decide +kernel
private theorem frame1920 : portion store 1920 1 := (portion.one (i:=1920) (n:=2) (tailChecks.join
(tailChecks.one (rest.prepend (a:=0) (n:=152) piece1920_0_0
piece1920_0_152))
(tailChecks.one (rest.prepend (a:=0) (n:=152) piece1920_1_0
piece1920_1_152))) (by decide +kernel))
private theorem piece1921_0_0 : rest store 1921 0 0 = true := by decide +kernel
private theorem piece1921_1_0 : rest store 1921 1 0 = true := by decide +kernel
private theorem frame1921 : portion store 1921 1 := (portion.one (i:=1921) (n:=2) (tailChecks.join
(tailChecks.one piece1921_0_0)
(tailChecks.one piece1921_1_0)) (by decide +kernel))
private theorem frame1922 : portion store 1922 1 := (portion.one (i:=1922) (n:=1) (tailChecks.one (show rest store 1922 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1923 : portion store 1923 1 := (portion.one (i:=1923) (n:=1) (tailChecks.one (show rest store 1923 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1924 : portion store 1924 1 := (portion.one (i:=1924) (n:=1) (tailChecks.one (show rest store 1924 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1925_0_0 : part store 1925 0 0 145 = true := by decide +kernel
private theorem piece1925_0_145 : part store 1925 0 145 145 = true := by decide +kernel
private theorem piece1925_0_290 : rest store 1925 0 290 = true := by decide +kernel
private theorem frame1925 : portion store 1925 1 := (portion.one (i:=1925) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=145) piece1925_0_0
(rest.prepend (a:=145) (n:=145) piece1925_0_145
piece1925_0_290))) (by decide +kernel))
private theorem piece1926_0_0 : part store 1926 0 0 142 = true := by decide +kernel
private theorem piece1926_0_142 : part store 1926 0 142 142 = true := by decide +kernel
private theorem piece1926_0_284 : part store 1926 0 284 142 = true := by decide +kernel
private theorem piece1926_0_426 : rest store 1926 0 426 = true := by decide +kernel
private theorem frame1926 : portion store 1926 1 := (portion.one (i:=1926) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece1926_0_0
(rest.prepend (a:=142) (n:=142) piece1926_0_142
(rest.prepend (a:=284) (n:=142) piece1926_0_284
piece1926_0_426)))) (by decide +kernel))
private theorem piece1927_0_0 : part store 1927 0 0 150 = true := by decide +kernel
private theorem piece1927_0_150 : rest store 1927 0 150 = true := by decide +kernel
private theorem frame1927 : portion store 1927 1 := (portion.one (i:=1927) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=150) piece1927_0_0
piece1927_0_150)) (by decide +kernel))
private theorem frame1928 : portion store 1928 1 := (portion.one (i:=1928) (n:=1) (tailChecks.one (show rest store 1928 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1929 : portion store 1929 1 := (portion.one (i:=1929) (n:=1) (tailChecks.one (show rest store 1929 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1930 : portion store 1930 1 := (portion.one (i:=1930) (n:=1) (tailChecks.one (show rest store 1930 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1931 : portion store 1931 1 := (portion.one (i:=1931) (n:=1) (tailChecks.one (show rest store 1931 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1932 : portion store 1932 1 := (portion.one (i:=1932) (n:=1) (tailChecks.one (show rest store 1932 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1933_0_0 : part store 1933 0 0 150 = true := by decide +kernel
private theorem piece1933_0_150 : rest store 1933 0 150 = true := by decide +kernel
private theorem frame1933 : portion store 1933 1 := (portion.one (i:=1933) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=150) piece1933_0_0
piece1933_0_150)) (by decide +kernel))
private theorem frame1934 : portion store 1934 1 := (portion.one (i:=1934) (n:=1) (tailChecks.one (show rest store 1934 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1935 : portion store 1935 1 := (portion.one (i:=1935) (n:=1) (tailChecks.one (show rest store 1935 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1936 : portion store 1936 1 := (portion.one (i:=1936) (n:=1) (tailChecks.one (show rest store 1936 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1937 : portion store 1937 1 := (portion.one (i:=1937) (n:=1) (tailChecks.one (show rest store 1937 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1938_0_0 : part store 1938 0 0 140 = true := by decide +kernel
private theorem piece1938_0_140 : part store 1938 0 140 141 = true := by decide +kernel
private theorem piece1938_0_281 : rest store 1938 0 281 = true := by decide +kernel
private theorem frame1938 : portion store 1938 1 := (portion.one (i:=1938) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=140) piece1938_0_0
(rest.prepend (a:=140) (n:=141) piece1938_0_140
piece1938_0_281))) (by decide +kernel))
private theorem frame1939 : portion store 1939 1 := (portion.one (i:=1939) (n:=1) (tailChecks.one (show rest store 1939 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1940_0_0 : part store 1940 0 0 150 = true := by decide +kernel
private theorem piece1940_0_150 : rest store 1940 0 150 = true := by decide +kernel
private theorem frame1940 : portion store 1940 1 := (portion.one (i:=1940) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=150) piece1940_0_0
piece1940_0_150)) (by decide +kernel))
private theorem frame1941 : portion store 1941 1 := (portion.one (i:=1941) (n:=1) (tailChecks.one (show rest store 1941 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1942 : portion store 1942 1 := (portion.one (i:=1942) (n:=1) (tailChecks.one (show rest store 1942 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1943 : portion store 1943 1 := (portion.one (i:=1943) (n:=1) (tailChecks.one (show rest store 1943 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1944 : portion store 1944 1 := (portion.one (i:=1944) (n:=1) (tailChecks.one (show rest store 1944 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1945 : portion store 1945 1 := (portion.one (i:=1945) (n:=1) (tailChecks.one (show rest store 1945 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1946_0_0 : part store 1946 0 0 142 = true := by decide +kernel
private theorem piece1946_0_142 : part store 1946 0 142 142 = true := by decide +kernel
private theorem piece1946_0_284 : part store 1946 0 284 142 = true := by decide +kernel
private theorem piece1946_0_426 : rest store 1946 0 426 = true := by decide +kernel
private theorem frame1946 : portion store 1946 1 := (portion.one (i:=1946) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece1946_0_0
(rest.prepend (a:=142) (n:=142) piece1946_0_142
(rest.prepend (a:=284) (n:=142) piece1946_0_284
piece1946_0_426)))) (by decide +kernel))
private theorem piece1947_0_0 : part store 1947 0 0 145 = true := by decide +kernel
private theorem piece1947_0_145 : part store 1947 0 145 145 = true := by decide +kernel
private theorem piece1947_0_290 : rest store 1947 0 290 = true := by decide +kernel
private theorem frame1947 : portion store 1947 1 := (portion.one (i:=1947) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=145) piece1947_0_0
(rest.prepend (a:=145) (n:=145) piece1947_0_145
piece1947_0_290))) (by decide +kernel))
private theorem frame1948 : portion store 1948 1 := (portion.one (i:=1948) (n:=1) (tailChecks.one (show rest store 1948 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1949 : portion store 1949 1 := (portion.one (i:=1949) (n:=1) (tailChecks.one (show rest store 1949 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1950 : portion store 1950 1 := (portion.one (i:=1950) (n:=1) (tailChecks.one (show rest store 1950 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1951 : portion store 1951 1 := (portion.one (i:=1951) (n:=1) (tailChecks.one (show rest store 1951 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1952 : portion store 1952 1 := (portion.one (i:=1952) (n:=1) (tailChecks.one (show rest store 1952 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1953 : portion store 1953 1 := (portion.one (i:=1953) (n:=1) (tailChecks.one (show rest store 1953 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1954 : portion store 1954 1 := (portion.one (i:=1954) (n:=1) (tailChecks.one (show rest store 1954 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1955 : portion store 1955 1 := (portion.one (i:=1955) (n:=1) (tailChecks.one (show rest store 1955 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1956 : portion store 1956 1 := (portion.one (i:=1956) (n:=1) (tailChecks.one (show rest store 1956 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1957 : portion store 1957 1 := (portion.one (i:=1957) (n:=1) (tailChecks.one (show rest store 1957 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1958 : portion store 1958 1 := (portion.one (i:=1958) (n:=1) (tailChecks.one (show rest store 1958 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1959 : portion store 1959 1 := (portion.one (i:=1959) (n:=1) (tailChecks.one (show rest store 1959 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1960_0_0 : part store 1960 0 0 85 = true := by decide +kernel
private theorem piece1960_0_85 : rest store 1960 0 85 = true := by decide +kernel
private theorem frame1960 : portion store 1960 1 := (portion.one (i:=1960) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=85) piece1960_0_0
piece1960_0_85)) (by decide +kernel))
private theorem frame1961 : portion store 1961 1 := (portion.one (i:=1961) (n:=1) (tailChecks.one (show rest store 1961 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1962 : portion store 1962 1 := (portion.one (i:=1962) (n:=1) (tailChecks.one (show rest store 1962 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1963_0_0 : part store 1963 0 0 117 = true := by decide +kernel
private theorem piece1963_0_117 : rest store 1963 0 117 = true := by decide +kernel
private theorem frame1963 : portion store 1963 1 := (portion.one (i:=1963) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=117) piece1963_0_0
piece1963_0_117)) (by decide +kernel))
private theorem piece1964_0_0 : part store 1964 0 0 139 = true := by decide +kernel
private theorem piece1964_0_139 : part store 1964 0 139 139 = true := by decide +kernel
private theorem piece1964_0_278 : part store 1964 0 278 139 = true := by decide +kernel
private theorem piece1964_0_417 : rest store 1964 0 417 = true := by decide +kernel
private theorem frame1964 : portion store 1964 1 := (portion.one (i:=1964) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=139) piece1964_0_0
(rest.prepend (a:=139) (n:=139) piece1964_0_139
(rest.prepend (a:=278) (n:=139) piece1964_0_278
piece1964_0_417)))) (by decide +kernel))
private theorem piece1965_0_0 : part store 1965 0 0 111 = true := by decide +kernel
private theorem piece1965_0_111 : rest store 1965 0 111 = true := by decide +kernel
private theorem frame1965 : portion store 1965 1 := (portion.one (i:=1965) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=111) piece1965_0_0
piece1965_0_111)) (by decide +kernel))
private theorem frame1966 : portion store 1966 1 := (portion.one (i:=1966) (n:=1) (tailChecks.one (show rest store 1966 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1967 : portion store 1967 1 := (portion.one (i:=1967) (n:=1) (tailChecks.one (show rest store 1967 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1968 : portion store 1968 1 := (portion.one (i:=1968) (n:=1) (tailChecks.one (show rest store 1968 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1969 : portion store 1969 1 := (portion.one (i:=1969) (n:=1) (tailChecks.one (show rest store 1969 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1970 : portion store 1970 1 := (portion.one (i:=1970) (n:=1) (tailChecks.one (show rest store 1970 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1971 : portion store 1971 1 := (portion.one (i:=1971) (n:=1) (tailChecks.one (show rest store 1971 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1972 : portion store 1972 1 := (portion.one (i:=1972) (n:=1) (tailChecks.one (show rest store 1972 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1973 : portion store 1973 1 := (portion.one (i:=1973) (n:=1) (tailChecks.one (show rest store 1973 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1974 : portion store 1974 1 := (portion.one (i:=1974) (n:=1) (tailChecks.one (show rest store 1974 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1975 : portion store 1975 1 := (portion.one (i:=1975) (n:=1) (tailChecks.one (show rest store 1975 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1976 : portion store 1976 1 := (portion.one (i:=1976) (n:=1) (tailChecks.one (show rest store 1976 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1977 : portion store 1977 1 := (portion.one (i:=1977) (n:=1) (tailChecks.one (show rest store 1977 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1978 : portion store 1978 1 := (portion.one (i:=1978) (n:=1) (tailChecks.one (show rest store 1978 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1979 : portion store 1979 1 := (portion.one (i:=1979) (n:=1) (tailChecks.one (show rest store 1979 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1980_0_0 : part store 1980 0 0 152 = true := by decide +kernel
private theorem piece1980_0_152 : rest store 1980 0 152 = true := by decide +kernel
private theorem frame1980 : portion store 1980 1 := (portion.one (i:=1980) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=152) piece1980_0_0
piece1980_0_152)) (by decide +kernel))
private theorem piece1981_0_0 : part store 1981 0 0 139 = true := by decide +kernel
private theorem piece1981_0_139 : part store 1981 0 139 139 = true := by decide +kernel
private theorem piece1981_0_278 : part store 1981 0 278 139 = true := by decide +kernel
private theorem piece1981_0_417 : rest store 1981 0 417 = true := by decide +kernel
private theorem frame1981 : portion store 1981 1 := (portion.one (i:=1981) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=139) piece1981_0_0
(rest.prepend (a:=139) (n:=139) piece1981_0_139
(rest.prepend (a:=278) (n:=139) piece1981_0_278
piece1981_0_417)))) (by decide +kernel))
private theorem frame1982 : portion store 1982 1 := (portion.one (i:=1982) (n:=1) (tailChecks.one (show rest store 1982 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1983 : portion store 1983 1 := (portion.one (i:=1983) (n:=1) (tailChecks.one (show rest store 1983 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1984 : portion store 1984 1 := (portion.one (i:=1984) (n:=1) (tailChecks.one (show rest store 1984 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1985 : portion store 1985 1 := (portion.one (i:=1985) (n:=1) (tailChecks.one (show rest store 1985 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1986 : portion store 1986 1 := (portion.one (i:=1986) (n:=1) (tailChecks.one (show rest store 1986 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1987_0_0 : part store 1987 0 0 141 = true := by decide +kernel
private theorem piece1987_0_141 : part store 1987 0 141 141 = true := by decide +kernel
private theorem piece1987_0_282 : rest store 1987 0 282 = true := by decide +kernel
private theorem frame1987 : portion store 1987 1 := (portion.one (i:=1987) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece1987_0_0
(rest.prepend (a:=141) (n:=141) piece1987_0_141
piece1987_0_282))) (by decide +kernel))
private theorem piece1988_0_0 : part store 1988 0 0 139 = true := by decide +kernel
private theorem piece1988_0_139 : part store 1988 0 139 139 = true := by decide +kernel
private theorem piece1988_0_278 : part store 1988 0 278 139 = true := by decide +kernel
private theorem piece1988_0_417 : rest store 1988 0 417 = true := by decide +kernel
private theorem frame1988 : portion store 1988 1 := (portion.one (i:=1988) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=139) piece1988_0_0
(rest.prepend (a:=139) (n:=139) piece1988_0_139
(rest.prepend (a:=278) (n:=139) piece1988_0_278
piece1988_0_417)))) (by decide +kernel))
private theorem piece1989_0_0 : part store 1989 0 0 85 = true := by decide +kernel
private theorem piece1989_0_85 : rest store 1989 0 85 = true := by decide +kernel
private theorem frame1989 : portion store 1989 1 := (portion.one (i:=1989) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=85) piece1989_0_0
piece1989_0_85)) (by decide +kernel))
private theorem frame1990 : portion store 1990 1 := (portion.one (i:=1990) (n:=1) (tailChecks.one (show rest store 1990 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1991 : portion store 1991 1 := (portion.one (i:=1991) (n:=1) (tailChecks.one (show rest store 1991 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1992 : portion store 1992 1 := (portion.one (i:=1992) (n:=1) (tailChecks.one (show rest store 1992 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece1993_0_0 : part store 1993 0 0 129 = true := by decide +kernel
private theorem piece1993_0_129 : rest store 1993 0 129 = true := by decide +kernel
private theorem frame1993 : portion store 1993 1 := (portion.one (i:=1993) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=129) piece1993_0_0
piece1993_0_129)) (by decide +kernel))
private theorem piece1994_0_0 : part store 1994 0 0 132 = true := by decide +kernel
private theorem piece1994_0_132 : part store 1994 0 132 133 = true := by decide +kernel
private theorem piece1994_0_265 : rest store 1994 0 265 = true := by decide +kernel
private theorem frame1994 : portion store 1994 1 := (portion.one (i:=1994) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=132) piece1994_0_0
(rest.prepend (a:=132) (n:=133) piece1994_0_132
piece1994_0_265))) (by decide +kernel))
private theorem piece1995_0_0 : part store 1995 0 0 142 = true := by decide +kernel
private theorem piece1995_0_142 : part store 1995 0 142 142 = true := by decide +kernel
private theorem piece1995_0_284 : part store 1995 0 284 142 = true := by decide +kernel
private theorem piece1995_0_426 : rest store 1995 0 426 = true := by decide +kernel
private theorem frame1995 : portion store 1995 1 := (portion.one (i:=1995) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece1995_0_0
(rest.prepend (a:=142) (n:=142) piece1995_0_142
(rest.prepend (a:=284) (n:=142) piece1995_0_284
piece1995_0_426)))) (by decide +kernel))
private theorem piece1996_0_0 : part store 1996 0 0 150 = true := by decide +kernel
private theorem piece1996_0_150 : rest store 1996 0 150 = true := by decide +kernel
private theorem frame1996 : portion store 1996 1 := (portion.one (i:=1996) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=150) piece1996_0_0
piece1996_0_150)) (by decide +kernel))
private theorem frame1997 : portion store 1997 1 := (portion.one (i:=1997) (n:=1) (tailChecks.one (show rest store 1997 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1998 : portion store 1998 1 := (portion.one (i:=1998) (n:=1) (tailChecks.one (show rest store 1998 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame1999 : portion store 1999 1 := (portion.one (i:=1999) (n:=1) (tailChecks.one (show rest store 1999 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2000 : portion store 2000 1 := (portion.one (i:=2000) (n:=1) (tailChecks.one (show rest store 2000 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2001_0_0 : part store 2001 0 0 141 = true := by decide +kernel
private theorem piece2001_0_141 : part store 2001 0 141 141 = true := by decide +kernel
private theorem piece2001_0_282 : rest store 2001 0 282 = true := by decide +kernel
private theorem frame2001 : portion store 2001 1 := (portion.one (i:=2001) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece2001_0_0
(rest.prepend (a:=141) (n:=141) piece2001_0_141
piece2001_0_282))) (by decide +kernel))
private theorem frame2002 : portion store 2002 1 := (portion.one (i:=2002) (n:=1) (tailChecks.one (show rest store 2002 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2003_0_0 : part store 2003 0 0 123 = true := by decide +kernel
private theorem piece2003_0_123 : rest store 2003 0 123 = true := by decide +kernel
private theorem frame2003 : portion store 2003 1 := (portion.one (i:=2003) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=123) piece2003_0_0
piece2003_0_123)) (by decide +kernel))
private theorem piece2004_0_0 : part store 2004 0 0 136 = true := by decide +kernel
private theorem piece2004_0_136 : part store 2004 0 136 137 = true := by decide +kernel
private theorem piece2004_0_273 : part store 2004 0 273 137 = true := by decide +kernel
private theorem piece2004_0_410 : rest store 2004 0 410 = true := by decide +kernel
private theorem frame2004 : portion store 2004 1 := (portion.one (i:=2004) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=136) piece2004_0_0
(rest.prepend (a:=136) (n:=137) piece2004_0_136
(rest.prepend (a:=273) (n:=137) piece2004_0_273
piece2004_0_410)))) (by decide +kernel))
private theorem piece2005_0_0 : part store 2005 0 0 142 = true := by decide +kernel
private theorem piece2005_0_142 : part store 2005 0 142 142 = true := by decide +kernel
private theorem piece2005_0_284 : part store 2005 0 284 142 = true := by decide +kernel
private theorem piece2005_0_426 : rest store 2005 0 426 = true := by decide +kernel
private theorem frame2005 : portion store 2005 1 := (portion.one (i:=2005) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece2005_0_0
(rest.prepend (a:=142) (n:=142) piece2005_0_142
(rest.prepend (a:=284) (n:=142) piece2005_0_284
piece2005_0_426)))) (by decide +kernel))
private theorem piece2006_0_0 : part store 2006 0 0 117 = true := by decide +kernel
private theorem piece2006_0_117 : rest store 2006 0 117 = true := by decide +kernel
private theorem frame2006 : portion store 2006 1 := (portion.one (i:=2006) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=117) piece2006_0_0
piece2006_0_117)) (by decide +kernel))
private theorem piece2007_0_0 : part store 2007 0 0 85 = true := by decide +kernel
private theorem piece2007_0_85 : rest store 2007 0 85 = true := by decide +kernel
private theorem frame2007 : portion store 2007 1 := (portion.one (i:=2007) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=85) piece2007_0_0
piece2007_0_85)) (by decide +kernel))
private theorem frame2008 : portion store 2008 1 := (portion.one (i:=2008) (n:=1) (tailChecks.one (show rest store 2008 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2009_0_0 : part store 2009 0 0 141 = true := by decide +kernel
private theorem piece2009_0_141 : part store 2009 0 141 141 = true := by decide +kernel
private theorem piece2009_0_282 : rest store 2009 0 282 = true := by decide +kernel
private theorem frame2009 : portion store 2009 1 := (portion.one (i:=2009) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece2009_0_0
(rest.prepend (a:=141) (n:=141) piece2009_0_141
piece2009_0_282))) (by decide +kernel))
private theorem frame2010 : portion store 2010 1 := (portion.one (i:=2010) (n:=1) (tailChecks.one (show rest store 2010 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2011_0_0 : part store 2011 0 0 136 = true := by decide +kernel
private theorem piece2011_0_136 : part store 2011 0 136 137 = true := by decide +kernel
private theorem piece2011_0_273 : part store 2011 0 273 137 = true := by decide +kernel
private theorem piece2011_0_410 : rest store 2011 0 410 = true := by decide +kernel
private theorem frame2011 : portion store 2011 1 := (portion.one (i:=2011) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=136) piece2011_0_0
(rest.prepend (a:=136) (n:=137) piece2011_0_136
(rest.prepend (a:=273) (n:=137) piece2011_0_273
piece2011_0_410)))) (by decide +kernel))
private theorem piece2012_0_0 : part store 2012 0 0 145 = true := by decide +kernel
private theorem piece2012_0_145 : rest store 2012 0 145 = true := by decide +kernel
private theorem frame2012 : portion store 2012 1 := (portion.one (i:=2012) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=145) piece2012_0_0
piece2012_0_145)) (by decide +kernel))
private theorem frame2013 : portion store 2013 1 := (portion.one (i:=2013) (n:=1) (tailChecks.one (show rest store 2013 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2014 : portion store 2014 1 := (portion.one (i:=2014) (n:=1) (tailChecks.one (show rest store 2014 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2015 : portion store 2015 1 := (portion.one (i:=2015) (n:=1) (tailChecks.one (show rest store 2015 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2016 : portion store 2016 1 := (portion.one (i:=2016) (n:=1) (tailChecks.one (show rest store 2016 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2017 : portion store 2017 1 := (portion.one (i:=2017) (n:=1) (tailChecks.one (show rest store 2017 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2018 : portion store 2018 1 := (portion.one (i:=2018) (n:=1) (tailChecks.one (show rest store 2018 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2019 : portion store 2019 1 := (portion.one (i:=2019) (n:=1) (tailChecks.one (show rest store 2019 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2020 : portion store 2020 1 := (portion.one (i:=2020) (n:=1) (tailChecks.one (show rest store 2020 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2021 : portion store 2021 1 := (portion.one (i:=2021) (n:=1) (tailChecks.one (show rest store 2021 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2022 : portion store 2022 1 := (portion.one (i:=2022) (n:=1) (tailChecks.one (show rest store 2022 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2023_0_0 : part store 2023 0 0 137 = true := by decide +kernel
private theorem piece2023_0_137 : part store 2023 0 137 138 = true := by decide +kernel
private theorem piece2023_0_275 : rest store 2023 0 275 = true := by decide +kernel
private theorem frame2023 : portion store 2023 1 := (portion.one (i:=2023) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=137) piece2023_0_0
(rest.prepend (a:=137) (n:=138) piece2023_0_137
piece2023_0_275))) (by decide +kernel))
private theorem piece2024_0_0 : part store 2024 0 0 152 = true := by decide +kernel
private theorem piece2024_0_152 : rest store 2024 0 152 = true := by decide +kernel
private theorem frame2024 : portion store 2024 1 := (portion.one (i:=2024) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=152) piece2024_0_0
piece2024_0_152)) (by decide +kernel))
private theorem frame2025 : portion store 2025 1 := (portion.one (i:=2025) (n:=1) (tailChecks.one (show rest store 2025 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2026 : portion store 2026 1 := (portion.one (i:=2026) (n:=1) (tailChecks.one (show rest store 2026 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2027 : portion store 2027 1 := (portion.one (i:=2027) (n:=1) (tailChecks.one (show rest store 2027 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2028 : portion store 2028 1 := (portion.one (i:=2028) (n:=1) (tailChecks.one (show rest store 2028 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2029 : portion store 2029 1 := (portion.one (i:=2029) (n:=1) (tailChecks.one (show rest store 2029 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2030 : portion store 2030 1 := (portion.one (i:=2030) (n:=1) (tailChecks.one (show rest store 2030 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2031_0_0 : part store 2031 0 0 137 = true := by decide +kernel
private theorem piece2031_0_137 : part store 2031 0 137 138 = true := by decide +kernel
private theorem piece2031_0_275 : rest store 2031 0 275 = true := by decide +kernel
private theorem frame2031 : portion store 2031 1 := (portion.one (i:=2031) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=137) piece2031_0_0
(rest.prepend (a:=137) (n:=138) piece2031_0_137
piece2031_0_275))) (by decide +kernel))
private theorem piece2032_0_0 : part store 2032 0 0 136 = true := by decide +kernel
private theorem piece2032_0_136 : part store 2032 0 136 137 = true := by decide +kernel
private theorem piece2032_0_273 : part store 2032 0 273 137 = true := by decide +kernel
private theorem piece2032_0_410 : rest store 2032 0 410 = true := by decide +kernel
private theorem frame2032 : portion store 2032 1 := (portion.one (i:=2032) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=136) piece2032_0_0
(rest.prepend (a:=136) (n:=137) piece2032_0_136
(rest.prepend (a:=273) (n:=137) piece2032_0_273
piece2032_0_410)))) (by decide +kernel))
private theorem frame2033 : portion store 2033 1 := (portion.one (i:=2033) (n:=1) (tailChecks.one (show rest store 2033 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2034 : portion store 2034 1 := (portion.one (i:=2034) (n:=1) (tailChecks.one (show rest store 2034 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2035 : portion store 2035 1 := (portion.one (i:=2035) (n:=1) (tailChecks.one (show rest store 2035 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2036 : portion store 2036 1 := (portion.one (i:=2036) (n:=1) (tailChecks.one (show rest store 2036 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2037 : portion store 2037 1 := (portion.one (i:=2037) (n:=1) (tailChecks.one (show rest store 2037 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2038 : portion store 2038 1 := (portion.one (i:=2038) (n:=1) (tailChecks.one (show rest store 2038 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2039 : portion store 2039 1 := (portion.one (i:=2039) (n:=1) (tailChecks.one (show rest store 2039 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2040 : portion store 2040 1 := (portion.one (i:=2040) (n:=1) (tailChecks.one (show rest store 2040 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2041 : portion store 2041 1 := (portion.one (i:=2041) (n:=1) (tailChecks.one (show rest store 2041 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2042 : portion store 2042 1 := (portion.one (i:=2042) (n:=1) (tailChecks.one (show rest store 2042 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2043 : portion store 2043 1 := (portion.one (i:=2043) (n:=1) (tailChecks.one (show rest store 2043 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2044 : portion store 2044 1 := (portion.one (i:=2044) (n:=1) (tailChecks.one (show rest store 2044 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2045_0_0 : part store 2045 0 0 136 = true := by decide +kernel
private theorem piece2045_0_136 : part store 2045 0 136 137 = true := by decide +kernel
private theorem piece2045_0_273 : part store 2045 0 273 137 = true := by decide +kernel
private theorem piece2045_0_410 : rest store 2045 0 410 = true := by decide +kernel
private theorem frame2045 : portion store 2045 1 := (portion.one (i:=2045) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=136) piece2045_0_0
(rest.prepend (a:=136) (n:=137) piece2045_0_136
(rest.prepend (a:=273) (n:=137) piece2045_0_273
piece2045_0_410)))) (by decide +kernel))
private theorem piece2046_0_0 : part store 2046 0 0 141 = true := by decide +kernel
private theorem piece2046_0_141 : rest store 2046 0 141 = true := by decide +kernel
private theorem frame2046 : portion store 2046 1 := (portion.one (i:=2046) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece2046_0_0
piece2046_0_141)) (by decide +kernel))
private theorem piece2047_0_0 : part store 2047 0 0 145 = true := by decide +kernel
private theorem piece2047_0_145 : rest store 2047 0 145 = true := by decide +kernel
private theorem frame2047 : portion store 2047 1 := (portion.one (i:=2047) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=145) piece2047_0_0
piece2047_0_145)) (by decide +kernel))
private theorem frame2048 : portion store 2048 1 := (portion.one (i:=2048) (n:=1) (tailChecks.one (show rest store 2048 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2049 : portion store 2049 1 := (portion.one (i:=2049) (n:=1) (tailChecks.one (show rest store 2049 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2050 : portion store 2050 1 := (portion.one (i:=2050) (n:=1) (tailChecks.one (show rest store 2050 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2051 : portion store 2051 1 := (portion.one (i:=2051) (n:=1) (tailChecks.one (show rest store 2051 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2052 : portion store 2052 1 := (portion.one (i:=2052) (n:=1) (tailChecks.one (show rest store 2052 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2053 : portion store 2053 1 := (portion.one (i:=2053) (n:=1) (tailChecks.one (show rest store 2053 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2054 : portion store 2054 1 := (portion.one (i:=2054) (n:=1) (tailChecks.one (show rest store 2054 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2055 : portion store 2055 1 := (portion.one (i:=2055) (n:=1) (tailChecks.one (show rest store 2055 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2056 : portion store 2056 1 := (portion.one (i:=2056) (n:=1) (tailChecks.one (show rest store 2056 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2057 : portion store 2057 1 := (portion.one (i:=2057) (n:=1) (tailChecks.one (show rest store 2057 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2058 : portion store 2058 1 := (portion.one (i:=2058) (n:=1) (tailChecks.one (show rest store 2058 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2059_0_0 : part store 2059 0 0 155 = true := by decide +kernel
private theorem piece2059_0_155 : rest store 2059 0 155 = true := by decide +kernel
private theorem frame2059 : portion store 2059 1 := (portion.one (i:=2059) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=155) piece2059_0_0
piece2059_0_155)) (by decide +kernel))
private theorem piece2060_0_0 : part store 2060 0 0 139 = true := by decide +kernel
private theorem piece2060_0_139 : part store 2060 0 139 139 = true := by decide +kernel
private theorem piece2060_0_278 : part store 2060 0 278 139 = true := by decide +kernel
private theorem piece2060_0_417 : rest store 2060 0 417 = true := by decide +kernel
private theorem frame2060 : portion store 2060 1 := (portion.one (i:=2060) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=139) piece2060_0_0
(rest.prepend (a:=139) (n:=139) piece2060_0_139
(rest.prepend (a:=278) (n:=139) piece2060_0_278
piece2060_0_417)))) (by decide +kernel))
private theorem piece2061_0_0 : part store 2061 0 0 145 = true := by decide +kernel
private theorem piece2061_0_145 : part store 2061 0 145 145 = true := by decide +kernel
private theorem piece2061_0_290 : rest store 2061 0 290 = true := by decide +kernel
private theorem frame2061 : portion store 2061 1 := (portion.one (i:=2061) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=145) piece2061_0_0
(rest.prepend (a:=145) (n:=145) piece2061_0_145
piece2061_0_290))) (by decide +kernel))
private theorem piece2062_0_0 : part store 2062 0 0 141 = true := by decide +kernel
private theorem piece2062_0_141 : part store 2062 0 141 141 = true := by decide +kernel
private theorem piece2062_0_282 : rest store 2062 0 282 = true := by decide +kernel
private theorem frame2062 : portion store 2062 1 := (portion.one (i:=2062) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=141) piece2062_0_0
(rest.prepend (a:=141) (n:=141) piece2062_0_141
piece2062_0_282))) (by decide +kernel))
private theorem piece2063_0_0 : part store 2063 0 0 142 = true := by decide +kernel
private theorem piece2063_0_142 : part store 2063 0 142 142 = true := by decide +kernel
private theorem piece2063_0_284 : part store 2063 0 284 142 = true := by decide +kernel
private theorem piece2063_0_426 : rest store 2063 0 426 = true := by decide +kernel
private theorem frame2063 : portion store 2063 1 := (portion.one (i:=2063) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=142) piece2063_0_0
(rest.prepend (a:=142) (n:=142) piece2063_0_142
(rest.prepend (a:=284) (n:=142) piece2063_0_284
piece2063_0_426)))) (by decide +kernel))
private theorem piece2064_0_0 : part store 2064 0 0 146 = true := by decide +kernel
private theorem piece2064_0_146 : rest store 2064 0 146 = true := by decide +kernel
private theorem frame2064 : portion store 2064 1 := (portion.one (i:=2064) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=146) piece2064_0_0
piece2064_0_146)) (by decide +kernel))
private theorem frame2065 : portion store 2065 1 := (portion.one (i:=2065) (n:=1) (tailChecks.one (show rest store 2065 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2066 : portion store 2066 1 := (portion.one (i:=2066) (n:=1) (tailChecks.one (show rest store 2066 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2067 : portion store 2067 1 := (portion.one (i:=2067) (n:=1) (tailChecks.one (show rest store 2067 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2068 : portion store 2068 1 := (portion.one (i:=2068) (n:=1) (tailChecks.one (show rest store 2068 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2069 : portion store 2069 1 := (portion.one (i:=2069) (n:=1) (tailChecks.one (show rest store 2069 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2070 : portion store 2070 1 := (portion.one (i:=2070) (n:=1) (tailChecks.one (show rest store 2070 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2071 : portion store 2071 1 := (portion.one (i:=2071) (n:=1) (tailChecks.one (show rest store 2071 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2072_0_0 : part store 2072 0 0 136 = true := by decide +kernel
private theorem piece2072_0_136 : part store 2072 0 136 137 = true := by decide +kernel
private theorem piece2072_0_273 : part store 2072 0 273 137 = true := by decide +kernel
private theorem piece2072_0_410 : rest store 2072 0 410 = true := by decide +kernel
private theorem frame2072 : portion store 2072 1 := (portion.one (i:=2072) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=136) piece2072_0_0
(rest.prepend (a:=136) (n:=137) piece2072_0_136
(rest.prepend (a:=273) (n:=137) piece2072_0_273
piece2072_0_410)))) (by decide +kernel))
private theorem piece2073_0_0 : part store 2073 0 0 118 = true := by decide +kernel
private theorem piece2073_0_118 : rest store 2073 0 118 = true := by decide +kernel
private theorem frame2073 : portion store 2073 1 := (portion.one (i:=2073) (n:=1) (tailChecks.one (rest.prepend (a:=0) (n:=118) piece2073_0_0
piece2073_0_118)) (by decide +kernel))
private theorem frame2074 : portion store 2074 1 := (portion.one (i:=2074) (n:=1) (tailChecks.one (show rest store 2074 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2075 : portion store 2075 1 := (portion.one (i:=2075) (n:=1) (tailChecks.one (show rest store 2075 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2076 : portion store 2076 1 := (portion.one (i:=2076) (n:=1) (tailChecks.one (show rest store 2076 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem frame2077 : portion store 2077 1 := (portion.one (i:=2077) (n:=1) (tailChecks.one (show rest store 2077 0 0 = true from by decide +kernel)) (by decide +kernel))
private theorem piece2078_0_0 : rest store 2078 0 0 = true := by decide +kernel
private theorem piece2078_1_0 : rest store 2078 1 0 = true := by decide +kernel
private theorem frame2078 : portion store 2078 1 := (portion.one (i:=2078) (n:=2) (tailChecks.join
(tailChecks.one piece2078_0_0)
(tailChecks.one piece2078_1_0)) (by decide +kernel))
theorem part23 : portion store 1919 160 := (portion.join
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame1919
frame1920)
(portion.join
frame1921
(portion.join
frame1922
frame1923)))
(portion.join
(portion.join
frame1924
frame1925)
(portion.join
frame1926
(portion.join
frame1927
frame1928))))
(portion.join
(portion.join
(portion.join
frame1929
frame1930)
(portion.join
frame1931
(portion.join
frame1932
frame1933)))
(portion.join
(portion.join
frame1934
frame1935)
(portion.join
frame1936
(portion.join
frame1937
frame1938)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame1939
frame1940)
(portion.join
frame1941
(portion.join
frame1942
frame1943)))
(portion.join
(portion.join
frame1944
frame1945)
(portion.join
frame1946
(portion.join
frame1947
frame1948))))
(portion.join
(portion.join
(portion.join
frame1949
frame1950)
(portion.join
frame1951
(portion.join
frame1952
frame1953)))
(portion.join
(portion.join
frame1954
frame1955)
(portion.join
frame1956
(portion.join
frame1957
frame1958))))))
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame1959
frame1960)
(portion.join
frame1961
(portion.join
frame1962
frame1963)))
(portion.join
(portion.join
frame1964
frame1965)
(portion.join
frame1966
(portion.join
frame1967
frame1968))))
(portion.join
(portion.join
(portion.join
frame1969
frame1970)
(portion.join
frame1971
(portion.join
frame1972
frame1973)))
(portion.join
(portion.join
frame1974
frame1975)
(portion.join
frame1976
(portion.join
frame1977
frame1978)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame1979
frame1980)
(portion.join
frame1981
(portion.join
frame1982
frame1983)))
(portion.join
(portion.join
frame1984
frame1985)
(portion.join
frame1986
(portion.join
frame1987
frame1988))))
(portion.join
(portion.join
(portion.join
frame1989
frame1990)
(portion.join
frame1991
(portion.join
frame1992
frame1993)))
(portion.join
(portion.join
frame1994
frame1995)
(portion.join
frame1996
(portion.join
frame1997
frame1998)))))))
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame1999
frame2000)
(portion.join
frame2001
(portion.join
frame2002
frame2003)))
(portion.join
(portion.join
frame2004
frame2005)
(portion.join
frame2006
(portion.join
frame2007
frame2008))))
(portion.join
(portion.join
(portion.join
frame2009
frame2010)
(portion.join
frame2011
(portion.join
frame2012
frame2013)))
(portion.join
(portion.join
frame2014
frame2015)
(portion.join
frame2016
(portion.join
frame2017
frame2018)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame2019
frame2020)
(portion.join
frame2021
(portion.join
frame2022
frame2023)))
(portion.join
(portion.join
frame2024
frame2025)
(portion.join
frame2026
(portion.join
frame2027
frame2028))))
(portion.join
(portion.join
(portion.join
frame2029
frame2030)
(portion.join
frame2031
(portion.join
frame2032
frame2033)))
(portion.join
(portion.join
frame2034
frame2035)
(portion.join
frame2036
(portion.join
frame2037
frame2038))))))
(portion.join
(portion.join
(portion.join
(portion.join
(portion.join
frame2039
frame2040)
(portion.join
frame2041
(portion.join
frame2042
frame2043)))
(portion.join
(portion.join
frame2044
frame2045)
(portion.join
frame2046
(portion.join
frame2047
frame2048))))
(portion.join
(portion.join
(portion.join
frame2049
frame2050)
(portion.join
frame2051
(portion.join
frame2052
frame2053)))
(portion.join
(portion.join
frame2054
frame2055)
(portion.join
frame2056
(portion.join
frame2057
frame2058)))))
(portion.join
(portion.join
(portion.join
(portion.join
frame2059
frame2060)
(portion.join
frame2061
(portion.join
frame2062
frame2063)))
(portion.join
(portion.join
frame2064
frame2065)
(portion.join
frame2066
(portion.join
frame2067
frame2068))))
(portion.join
(portion.join
(portion.join
frame2069
frame2070)
(portion.join
frame2071
(portion.join
frame2072
frame2073)))
(portion.join
(portion.join
frame2074
frame2075)
(portion.join
frame2076
(portion.join
frame2077
frame2078))))))))
end SquareFreeLists.QueryBatch
