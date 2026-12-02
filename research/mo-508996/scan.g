# Exact profile counts from the GAP Library of Tables of Marks.
# Run: gap -q -b scan.g > scan.txt
if LoadPackage("tomlib") <> true then Error("TomLib is required"); fi;
SizeScreen([240, 24]);;
ScanTable := function(name)
  local tom, orders, subs, counts, n, last, inv, pos, a,b,c, x,y,z, h,j,
        exact,all,orbits,ord, profiles;
  tom := TableOfMarks(name);
  orders := OrdersTom(tom); n := Length(orders); ord := orders[n];
  if IsPrimeInt(ord) or ord < 60 then return; fi;
  subs := SubsTom(tom); counts := NrSubsTom(tom); last := counts[n];
  # Each entry in the last row counts G-conjugates. A proper subgroup
  # is normal exactly when that number is 1.
  if Number(last,i->i=1) <> 2 then return; fi;
  inv := Positions(orders,2); profiles := 0;
  pos := List(inv,k -> List([1..n], function(h)
    local j;
    j := PositionSorted(subs[h], k);
    if j > Length(subs[h]) or subs[h][j] <> k then return 0; fi;
    return counts[h][j];
  end));
  for a in [1..Length(inv)] do
    for b in [a..Length(inv)] do
      for c in [b..Length(inv)] do
        x:=pos[a]; y:=pos[b]; z:=pos[c]; exact:=[];
        for h in [1..n] do
          all := x[h]*y[h]*z[h];
          if all > 0 then
            for j in [1..Length(subs[h])-1] do
              all := all-counts[h][j]*exact[subs[h][j]];
            od;
          fi;
          if all < 0 then Error("inconsistent subgroup counts"); fi;
          exact[h] := all;
        od;
        if exact[n] mod ord <> 0 then Error("nonintegral regular orbit count"); fi;
        orbits:=QuoInt(exact[n],ord);
        Print("PROFILE ",name," ",ord," ",inv[a]," ",inv[b]," ",inv[c]," ",orbits,"\n");
        profiles:=profiles+1;
      od;
    od;
  od;
  Print("GROUP ",name," ",ord," ",n," ",Length(inv)," ",profiles,"\n");
end;;
Print("VERSIONS ",GAPInfo.Version," ",PackageInfo("tomlib")[1].Version,"\n");
for name in AllLibTomNames() do ScanTable(name); UnloadTableOfMarksData(); od;
Print("COMPLETE\n"); QUIT;
