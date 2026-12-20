# Compare all central characters with direct class sums in small groups.
# Run with gap -q -r -A --quitonbreak examples.g
# Tested with GAP 4.16.1 and Thomas Breuer's CTblLib 1.3.11.
if LoadPackage("CTblLib") <> true then Error("CTblLib required"); fi;
ReduceAWC := function(z,p)
    local m,pp,a,c,y;
    if not IsCycInt(z) then Error("nonintegral class scalar"); fi;
    m := Conductor(z);
    # Kill the p-power part of each root of unity before reducing.
    if m mod p = 0 then
        pp := p^PValuation(m,p);
        a := ChineseRem([pp,m/pp],[0,1]);
        c := CoeffsCyc(z,m);
        z := Sum([1..m], i -> c[i]*E(m)^((i-1)*a));
    fi;
    y := FrobeniusCharacterValue(z,p);
    if y = fail then Error("field too large for reduction"); fi;
    return y;
end;

# Each column lists the local classes hit by a global class, with multiplicity.
ColumnsAWC := function(cc,N,t,f)
    local classes;
    classes := ConjugacyClasses(t);
    return List(cc,C -> List(Filtered(AsList(C),g -> g in N),
        g -> PositionProperty(classes,d -> f(g) in d)));
end;

InducedKeyAWC := function(p,columns,chi)
    return List(columns,J -> ReduceAWC(Sum(J,j -> chi[j])/chi[1],p));
end;

# Identify the normalizer block by central characters, independently of the weights.
CorrespondentsAWC := function(p,q,N,cc,keys,defect,result)
    local d,t,ord,reg,cols,b,rows,hit,rank;
    d := PValuation(Size(q),p);
    if not d in defect then return; fi;
    t := CharacterTable(N);
    ord := PrimeBlocks(t,p);
    reg := Filtered([1..NrConjugacyClasses(t)], j -> OrdersClassRepresentatives(t)[j] mod p <> 0);
    cols := ColumnsAWC(cc,N,t,IdFunc);
    for b in Positions(ord.defect,d) do
        rows := Irr(t){Positions(ord.block,b)};
        hit := Position(keys,InducedKeyAWC(p,cols,rows[1]));
        if hit = fail or defect[hit] <> d or IsBound(result[hit]) then
            Error("normalizer block has no unique target of the same defect");
        fi;
        rank := RankMat(List(rows,x -> x{reg}));
        result[hit] := rec(count:=rank, group:=q);
    od;
end;

# Lift e_B by summing the ordinary primitive idempotents in the block.
# Its p-part denominator cancels integrally before reduction.
BlockElementsAWC := function(t,p,blocks)
    local pp,den;
    pp := p^PValuation(Size(t),p);
    den := (Size(t)/pp)*Z(p)^0;
    return List(Set(blocks),b -> List([1..NrConjugacyClasses(t)],j ->
        ReduceAWC(Sum(Irr(t){Positions(blocks,b)},
            chi -> chi[1]*ComplexConjugate(chi[j]))/pp,p)/den));
end;

# Restrict each idempotent to the normalizer, then add coefficients in each coset.
ProjectAWC := function(cc,es,pi,k)
    local coset;
    coset := function(c)
        local n;
        n := PreImagesRepresentative(pi,Representative(c));
        return List(Elements(Kernel(pi)), g -> PositionProperty(cc,C -> n*g in C));
    end;
    return List(List(ConjugacyClasses(k),coset), J -> List(es,e -> Sum(J,j -> e[j])));
end;

# Compare two ways to obtain the number of simple modules in each block.
GlobalAWC := function(G,p,tableName)
    local t,cc,irr,blocks,keys,reg,b,i,s,r,bt,dec,a,e,defect,expected,es;
    t := CharacterTable(G);
    irr := Irr(t);
    cc := ConjugacyClasses(t);
    reg := Filtered([1..Length(cc)], j -> Order(Representative(cc[j])) mod p <> 0);
    blocks := PrimeBlocks(t,p);
    defect := blocks.defect;
    blocks := blocks.block;
    keys := [];
    expected := [];
    bt := t mod p;
    if bt <> fail then
        dec := DecompositionMatrix(bt);
    else
        # Match both axes of the ordinary table before using library data.
        a := CharacterTable(tableName);
        if a = fail then Error("no ordinary table for ",tableName); fi;
        e := TransformingPermutationsCharacterTables(t,a);
        if e = fail or not ForAll([1..Length(irr)], i ->
            Permuted(ValuesOfClassFunction(irr[i]),e.columns) =
              ValuesOfClassFunction(Irr(a)[i^e.rows])) then Error("table mismatch"); fi;
        bt := a mod p;
        if bt = fail then Error("no Brauer table for ",tableName," at ",p); fi;
        dec := List([1..Length(irr)], i -> DecompositionMatrix(bt)[i^e.rows]);
    fi;
    if Length(Irr(bt)) <> Length(reg) then Error("wrong Brauer table"); fi;
    for b in Set(blocks) do
        i := Positions(blocks,b);
        s := Set(irr{i}, x -> List([1..Length(cc)], j ->
            ReduceAWC(Size(cc[j])*x[j]/x[1],p)));
        if Length(s) <> 1 or s[1] in keys then Error("ambiguous block"); fi;
        keys[b] := s[1];
        # The ordinary rows restricted to p-regular classes span the block.
        r := RankMat(List(irr{i}, x -> x{reg}));
        if r = 0 or r <> Number(TransposedMat(dec{i}), x -> not IsZero(x)) then
            Error("decomposition matrix and restriction ranks disagree");
        fi;
        expected[b] := r;
    od;
    if Sum(expected) <> Length(reg) then Error("missing regular classes"); fi;
    es := BlockElementsAWC(t,p,blocks);
    if keys*TransposedMat(es) <> IdentityMat(Length(keys),GF(p)) then
        Error("wrong idempotent action");
    fi;
    return rec(cc:=cc, keys:=keys, idempotents:=es, sizes:=expected, defect:=defect);
end;

# The Brauer image at Q keeps the coefficients supported on the centralizer.
# It should be nonzero precisely for Q contained in a conjugate of D.
CheckBrauerAWC := function(G,subgroups,data,corr)
    local defects,q,z,cols,b,br;
    defects := List(corr,r -> AsList(ConjugacyClassSubgroups(G,r.group)));
    for q in subgroups do
        z := Centralizer(G,q);
        cols := Set(Elements(z),g -> PositionProperty(data.cc,C -> g in C));
        for b in [1..Length(corr)] do
            br := ForAny(cols,j -> not IsZero(data.idempotents[b][j]));
            if br <> ForAny(defects[b],D -> IsSubgroup(D,q)) then
                Error("wrong Brauer support");
            fi;
        od;
    od;
end;

CheckAWC := function(G,p,tableName)
    local data,keys,expected,counts,corr,top,syl,pr,nd,subgroups,q,N,pi,k,
          columns,proj,chi,label,hit,vals,b,ab,strict,delta;
    data := GlobalAWC(G,p,tableName);
    keys := data.keys;
    expected := data.sizes;
    delta := IdentityMat(Length(keys),GF(p));
    counts := List(keys, x -> 0);
    corr := [];
    top := ShallowCopy(counts);
    syl := Normalizer(G,SylowSubgroup(G,p));
    pr := Number(ConjugacyClasses(syl), C -> Order(Representative(C)) mod p <> 0);
    if pr > Sum(expected) then Error("Sylow bound failed"); fi;
    nd := 0;
    subgroups := Filtered(List(ConjugacyClassesSubgroups(G),Representative),
        q -> Size(q) = p^PValuation(Size(q),p));
    for q in subgroups do
        N := Normalizer(G,q);
        CorrespondentsAWC(p,q,N,data.cc,keys,data.defect,corr);
        pi := NaturalHomomorphismByNormalSubgroup(N,q);
        k := CharacterTable(Image(pi));
        columns := ColumnsAWC(data.cc,N,k,g -> Image(pi,g));
        proj := ProjectAWC(data.cc,data.idempotents,pi,k);
        for chi in Irr(k) do
            if PValuation(chi[1],p) <> PValuation(Size(k),p) then continue; fi;
            if PCore(N,p) <> q then Error("nonradical weight"); fi;
            label := InducedKeyAWC(p,columns,chi);
            hit := Position(keys,label);
            if hit = fail then Error("class sums do not induce a block"); fi;
            vals := List([1..Length(chi)], j ->
                ReduceAWC(SizesConjugacyClasses(k)[j]*chi[j]/chi[1],p));
            if vals * proj <> delta[hit] then Error("projection disagrees with class test"); fi;
            counts[hit] := counts[hit]+1;
            if Size(q) > p^data.defect[hit] then Error("defect too small"); fi;
            if Size(q) = p^data.defect[hit] then top[hit] := top[hit]+1; fi;
            if chi[1] mod p = 0 then nd := nd + 1; fi;
        od;
    od;
    if counts <> expected then Error("wrong block multiplicities"); fi;
    ab := 0;
    strict := 0;
    for b in [1..Length(keys)] do
        if not IsBound(corr[b]) or corr[b].count <> top[b] or top[b] > expected[b] then
            Error("wrong contribution at a defect group");
        fi;
        if IsAbelian(corr[b].group) then
            ab := ab+1;
            if top[b] <> expected[b] then
                Error("abelian defect equality failed for ",StructureDescription(G)," at ",p);
            fi;
        fi;
        if top[b] < expected[b] then strict := strict+1; fi;
    od;
    CheckBrauerAWC(G,subgroups,data,corr);
    Print(StructureDescription(G)," p=",p," global ",expected," local ",top,
        " regular ",Sum(expected),"/",pr,"\n");
    return [1,Length(counts),Sum(counts),nd,ab,strict];
end;

# The optional table names identify the specific CTblLib records used when
# a Brauer table is unavailable for a group constructed in GAP.
samples := [
    [Group(()),"1"], [CyclicGroup(IsPermGroup,3),"C3"],
    [SymmetricGroup(3),"S3"], [DihedralGroup(IsPermGroup,8),"D8"],
    [AlternatingGroup(4),"A4"], [SymmetricGroup(4),"S4"],
    [DirectProduct(CyclicGroup(IsPermGroup,2),SymmetricGroup(3)),"D12"],
    [DirectProduct(CyclicGroup(IsPermGroup,3),AlternatingGroup(4)),"C3xA4"],
    [SL(2,3),"SL(2,3)"], [AlternatingGroup(5),"A5"], [SymmetricGroup(5),"S5"],
    [SL(2,5),"2.A5"], [PSL(2,7),"L3(2)"], [AlternatingGroup(6),"A6"],
    [SymmetricGroup(6),"S6"], [PSL(2,8),"L2(8)"], [PSL(2,11),"L2(11)"]
];
totals := [0,0,0,0,0,0];
for sample in samples do
    for prime in [2,3,5,7,11] do
        totals := totals + CheckAWC(sample[1],prime,sample[2]);
    od;
od;
Print("Passed ",totals[1]," group-prime cases, ",totals[2]," blocks, ",
    totals[3]," weights, including ",totals[4]," with degree divisible by p.\n",
    totals[5]," abelian defect blocks, ",totals[6]," strict normalizer bounds.\n");

# Enumerate the ordered tuples in Weighted covers, §6.
CheckTuples := function(G,words,want)
    local tuples,x,y,w,t;
    tuples := [];
    for w in words do
        for x in G do
            for y in G do
                if x*y/x/y*Product(w) = One(G) then
                    t := Concatenation([x,y],w);
                    if Group(t) = G then Add(tuples,t); fi;
                fi;
            od;
        od;
    od;
    if Length(Orbits(G,tuples,OnTuples)) <> want or
       Length(tuples) <> Index(G,Center(G))*want then
        Error("incorrect tuple or orbit count");
    fi;
    Print(StructureDescription(G),", ",Length(words[1])," letters of order ",
          Order(words[1][1]),", ",want," orbits\n");
end;
s3 := SymmetricGroup(3);
letters := p -> Filtered(AsList(s3),g -> Order(g) = p);
for n in [2,4] do CheckTuples(s3,Tuples(letters(2),n),2*(3^n-1)); od;
for n in [1,3,9] do CheckTuples(s3,Tuples(letters(3),n),3*2^(n-1)); od;
mixed := DirectProduct(s3,CyclicGroup(IsPermGroup,3));
sixes := Filtered(AsList(mixed),g -> Order(g) = 6);
CheckTuples(mixed,Filtered(Tuples(sixes,2),w -> not IsConjugate(mixed,w[1],w[2])),288);
QUIT;
