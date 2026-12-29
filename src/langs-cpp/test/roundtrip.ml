(* Run with dune runtest src/langs-cpp/test. No system headers required. *)
module B = Cpp_base.Cpp_lib_base
module X = Diffast_misc.Xchannel
module XML = Diffast_misc.XML
module OC = Diffast_core.Spec_base.OutChannel

let temp ext f =
  let p = Filename.temp_file "diffast-c-" ext in
  Fun.protect ~finally:(fun () -> Sys.remove p) (fun () -> f p)

let options () =
  let o = new Diffast_core.Parser_options.c in
  o#set_no_collapse_flag;
  o

let parse path =
  let o = options () in
  (new B.tree_builder o)#build_tree (Diffast_misc.Fs.file_of_path o path)

let rec check (a : Diffast_core.Spec.node_t) (b : Diffast_core.Spec.node_t) =
  let x, y = a#data, b#data in
  if B.Tree.get_lab a <> B.Tree.get_lab b ||
     x#get_prefix <> y#get_prefix || x#get_suffix <> y#get_suffix ||
     x#get_delimiters <> y#get_delimiters ||
     x#has_ordinal <> y#has_ordinal ||
     a#initial_nchildren <> b#initial_nchildren then
    failwith ("changed node: " ^ x#label ^ " -> " ^ y#label);
  Array.iteri (fun i child ->
    if x#get_ordinal i <> y#get_ordinal i then
      failwith ("changed child role: " ^ x#label);
    check child b#initial_children.(i)
  ) a#initial_children

let run (source, fragment) =
  temp ".c" (fun src ->
    Out_channel.with_open_bin src (fun ch -> output_string ch source);
    let t = parse src in
    let unparse (tree : Diffast_core.Spec.tree_t) =
      temp ".c" (fun dst ->
        Out_channel.with_open_bin dst (fun ch -> tree#unparse_ch (OC.of_pervasives ch));
        let text = In_channel.with_open_bin dst In_channel.input_all in
        if not (String.contains text ';') then failwith text;
        (try ignore (Str.search_forward (Str.regexp_string fragment) text 0)
         with Not_found -> failwith ("missing " ^ fragment ^ " in " ^ text));
        check t#root (parse dst)#root)
    in
    unparse t;
    let restore node =
      let u = (new B.tree_builder (options ()))#from_xnode node in
      check t#root u#root;
      unparse u
    in
    temp ".xml" (fun xml ->
      t#dump_astml xml;
      (match (XML.parse_file ~strict:true xml)#children with
       | [node] -> restore node
       | _ -> failwith "expected one ASTML root");
      X.dump xml (fun ch -> t#dump_subtree_for_delta_ch t#root [] ch);
      restore (XML.parse_file ~strict:true xml)))

let () =
  List.iter run [
    {|int f(int x) { return x + 1; }|}, "return x + 1;";
    {|#include <assert.h>
int f(int x) { assert(x > 0); return x; }|}, "assert(x > 0);";
    {|#include "demo.h"
int f(int x) { uv_timer_init(x, &x); return x; }|}, "uv_timer_init(x, &x);";
    {|const char *f(void) { return "a&b < > ' \" \\ \n &amp;"; }|}, {|&amp;";|};
    {|int f(void) { return '\n'; }|}, {|return '\n';|};
    {|#define PLUS(x) ((x) + 1)
int f(int a) { return PLUS(a); }|}, "PLUS(a);";
    {|int f(int x) { return g(x); }|}, "g(x);";
    {|int f(int x) { foo(); foo(bar(x), x); return x; }|}, "foo(bar(x), x);";
    {|int f(int x) { ql_foreach(i, x, t) { foo(i); } return x; }|},
      "ql_foreach(i, x, t) {";
    {|struct S { int x; }; int f(struct S *s) { return s->x; }|}, "int x;";
    {|union U { int i; double d; };|}, "double d;";
    {|typedef enum { ZERO = 0, ONE, TWO = 1 << 1, } Number;|}, "ZERO = 0,";
    {|struct Empty {}; union None {};|}, "union None {};";
    {|struct S { int a,b; unsigned f:1, g:2; unsigned :0; int x[]; };|},
      "unsigned f:1, g:2;";
    {|typedef struct { union { int a; long b; } u; enum { RED, BLUE } color; } Item;|},
      "} color;";
    {|struct Node { struct Node *next; char name[12]; };|}, "char name[12];";
    {|typedef struct S { long a; } __attribute__((packed)) S;|},
      "} __attribute__((packed)) S;";
    {|struct S
#if F
{ int x; }
#else
{ long y; }
#endif
;|}, "long y;";
    {|enum X { A,
#ifdef BVAL
B,
#endif
C };|}, "B,";
    {|typedef enum { A, B } __attribute__((packed)) E;|},
      "} __attribute__((packed)) E;";
    {|struct __attribute__((packed)) Node *n;|}, "struct __attribute__((packed)) Node";
    {|enum T { A,
#define Z 1
B=Z, C };|}, "B = Z,";
    {|int a[] = {1,2,3,};|},
      "{1, 2, 3,}";
    {|struct S {int x,y;}; struct S s = {.x=1, .y=2};|},
      "{.x = 1, .y = 2}";
    {|int a[6] = {[1 ... 3]=4,[5]=9};|},
      "[1 ... 3] = 4, [5] = 9";
    {|int a[] = {[0]=2,3,4,[5]=9,};|},
      "{[0] = 2, 3, 4, [5] = 9}";
    {|int a[] = {1,[3]=4,5};|},
      "{1, [3] = 4, 5}";
    {|struct S {int x,y;}; struct S s={x:1, y:2};|},
      "{x: 1, y: 2}";
    {|struct P {int a[3]; int x;}; struct P p = {.a[0]=2, .a[2]=4, .x=3};|},
      ".a[0] = 2, .a[2] = 4";
    {|struct P {int a[3]; int x;}; struct P p = {.a={1,2,3}, .x=3};|},
      ".a = {1, 2, 3}, .x = 3";
    {|struct S {int x,y;}; struct S a[] = {{.x=1,.y=2},{.x=3,.y=4}};|},
      "{.x = 1, .y = 2}, {.x = 3, .y = 4}";
    {|int a[3] = {}; int b[][2] = {{1,2},{3,4},};|},
      "{{1, 2}, {3, 4},}";
    {|int a[] = {1
#if F
,2
#endif
};|},
      "#if F\n, 2";
    {|int a[] = {[0]=0,
#if F
[1]=1,[2]=2,
#endif
[3]=3};|},
      "[1] = 1, [2] = 2,";
    {|int a[] = {
#define VALUE 2
VALUE
#undef VALUE
};|},
      "#undef VALUE\n}";
    {|#define PAIR(a,b) {a,b}
int a[]=PAIR(1,2);|},
      "{a, b}";
    {|#define ZERO {0,0}
int a[]=ZERO;|},
      "#define ZERO {0, 0}";
    {|#define ZERO {{1,2},{3,4}}
int a[][2]=ZERO;|},
      "#define ZERO {{1, 2}, {3, 4}}";
    {|struct S {int x,y;}; int f(void) { return ((struct S){.x=1,.y=2}).x; }|},
      "{.x = 1, .y = 2}";
    {|#define CTL(c) 0, NULL, c##_ctl
#define NULL 0
int x_ctl; int f(void){ int a[] = {CTL(x)}; return a[0]; }|},
      "0, NULL, c##_ctl";
    {|#define MAKE_CMD(a,b,c,d,e) a,b,c,d,e
int a[] = {MAKE_CMD(1,2,3,4,5)};|},
      ") a, b, c, d, e";
    {|int a[] = {[0]=1,
#if F
[1]=2,
#if G
[2]=3,
#endif
#endif
[3]=4};|},
      "[2] = 3,";
    {|#define LOG(fmt, ...) trace(fmt, __VA_ARGS__)
void trace(const char *, ...); void f(void){LOG("x",1);}|},
      "LOG(fmt, ...)";
    {|#define LOG(...) trace(__VA_ARGS__)
void trace(int); void f(void){LOG(1);}|},
      "LOG(...)";
    {|#define SUM(a,b,...) ((a)+(b)+(__VA_ARGS__))
int v=SUM(1,2,3);|},
      "SUM(a, b, ...)";
    {|#define WRAP(fmt, args...) trace(fmt,args)
void trace(const char*,int); void f(void){ WRAP("a",1); }|},
      "WRAP(fmt, args...)";
    {|#define WRAP(args...) trace(args)
void trace(int); void f(void){ WRAP(1); }|},
      "WRAP(args...)";
    {|#define M(fmt,...)
void f(void) { M("a",1); }|},
      "M(fmt, ...)";
    {|#define STATIC_ASSERT(x) _Static_assert(x, #x)
STATIC_ASSERT(sizeof (int)>0);
int i;|},
      "STATIC_ASSERT(sizeof (int) > 0);";
    {|#define DECL(x) int x
DECL(foo);
DECL(bar);|},
      "DECL(foo);\nDECL(bar);";
    {|#define MAKE(x) int x;
MAKE(foo)
MAKE(bar)|},
      "MAKE(foo)\nMAKE(bar)\n";
    {|#define SET(x) do { (x)=1; } while(0)
void f(int x){if (x) SET(x); else SET(x);}|},
      "} while (0)\n";
    {|#define SET2(x) do { (x)=1; } while(0);
void f(int x){SET2(x)}|},
      "} while (0);\n";
    {|int f(int n) {do {n--;} while(n>0); return n;}|},
      "} while (n > 0);";
    {|#define STUFF(x) { f(x); g(x); }
void f(int); void g(int); void h(int n){STUFF(n)}|},
      "f(x);";
    {|#define STR_SEP ";"
const char *f(void){return STR_SEP STR_SEP;}|},
      "STR_SEP STR_SEP";
    {|#define F(x) asm ("nop" : : "r" (x));
void f(int x){ F(x) }|},
      "asm(\"nop\"::\"r\"(x));";
    {|#define B +
int f(int x) { return x B x; }|},
      "return x B x;";
    {|#define PATH_SEP ":"
char *strstr(const char *, const char *); int f(char *s){return strstr(s, PATH_SEP PATH_SEP)!=0;}|},
      "PATH_SEP PATH_SEP";
    {|#define RB_HEAD(name,type) struct name { struct type *root; }
RB_HEAD(t, node);
int a;|},
      "node);";
    {|#define FN(a, b, more...) call(a,b,more)
int call(int,int,int); int f(void){ return FN(1,2,3); }|},
      "FN(a, b, more...)";
    {|#define D(x) int x
#if F
D(value);
#else
D(other);
#endif
int a;|},
      "D(value);";
    {|#define LOG1(fmt,...) do { trace(fmt, ##__VA_ARGS__); } while(0)
void trace(const char*,...); void f(void){ LOG1("x"); }|},
      "LOG1(fmt, ...)";
    {|#define GET(t,str) hashpow2(t, (str)->hash)
struct S { int hash; }; int hashpow2(int,int); int f(struct S *s){return GET(1,s);}|},
      "(str)->hash";
    {|#define Protect(x) do { x; } while (0)
void f(int); void g(int); void t(int a){Protect(f(a); g(a));}|},
      "Protect(f(a); g(a));";
    {|#define FORWARD(x) inner((x)->a.b)
struct A { int b; }; struct S { struct A a; }; int inner(int); int f(struct S *s) {return FORWARD(s);}|},
      "(x)->a.b";
    (* Goto operands, trailing type attributes and K&R declarations. *)
    {|int f(int x){if(x)goto error;return 0;error:return 1;}|},
      "goto error;";
    {|void f(void *p) { goto *p; }|},
      "goto *p;";
    {|typedef int Word; void f(void){Word __attribute__((aligned(16))) w;}|},
      "Word __attribute__((aligned (16))) w;";
    {|int f(a,b) int a; int b; {return a+b;}|},
      "int a; int b;";
    {|int f(a,b) int a,b; {return a+b;}|},
      "int a, b;";
    (* A macro condition with and without outer parentheses. *)
    {|#define CHECK(t,n) ((t)(n))
typedef int node_t;
int f(int n){if (CHECK(node_t,n)) return 1; return 0;}|},
      "if (CHECK(node_t,";
    {|#define OK(x) ((x)>0)
int f(int n){if (OK(n)) return 1; else return 0;}|},
      "if (OK(n))";
    {|#define OK(x) ((x)>0)
int f(int n){if OK(n) return 1; return 0;}|},
      "if OK(n)";
    (* Spelling is local to each use of defined. *)
    {|#if defined F && !defined(G)
int x;
#else
int y;
#endif|},
      "defined F && !defined(G)";
    {|#if defined(F) || defined F
int x;
#elif defined G
int y;
#endif|},
      "defined(F) || defined F";
    (* Leading and trailing operators, including a shared if condition. *)
    {|int f(int a,int b){return a
#if F
|| b
#endif
;}|},
      "|| b";
    {|int f(int a,int b){return a
#if F
&& b
#endif
;}|},
      "&& b";
    {|int f(int a,int b,int c){return a &&
#if F
b &&
#endif
c;}|},
      "b &&";
    {|int f(int a,int b,int c){return a ||
#if F
b ||
#endif
c;}|},
      "b ||";
    {|int f(int a,int b){
#if F
if (a ||
#else
if (
#endif
b) {return 1;}
return 0;}|},
      "if (a ||\n";
    {|int f(int a,int b){
#if F
if (a &&
#else
if (
#endif
b) {return 1;}
return 0;}|},
      "if (a &&\n";
    (* Bitwise OR fragments with several preprocessor alternatives. *)
    {|int f(void){ int x; x =
#if F
1 |
#endif
#if G
2 |
#endif
4; return x;}|},
      "2 |";
    {|int f(void){return
#if F
1 |
#elif G
2 |
#else
4 |
#endif
8;}|},
      "4 |";
    (* Commas in the alternatives or after the entire section. *)
    {|int f(int,int,int,int);
int g(void){return f(1,
#if F
2,3,
#else
4,5,
#endif
6);}|},
      "5,\n";
    {|int f(int,int,int);
int g(void){return f(1,
#if F
2
#else
4
#endif
,6);}|},
      " , 6);";
    (* A delimiter macro inside one argument is a leaf. *)
    {|#define yell(str, ...) printf("ERROR! " str "\\n", __VA_ARGS__)
int printf(const char *, ...);
void f(void) { yell("%d",42); }|},
      "\"ERROR! \" str";
    {|#define TEST_DESC(name, ...) printf("test " name "!", __VA_ARGS__);
int printf(const char *, ...);
void f(void) { TEST_DESC("%d",42) }|},
      "\"test \" name";
    (* Ordinary expressions and shared continuations. *)
    {|int f(int x){return x || (x && x) || x;}|},
      "return x || (x && x) || x;";
    {|int f(int, int);
int g(void) {
#if F
f(0,
#else
f(1,
#endif
2);
return 0;}|},
      "2)\n";
    {|int f(int a,int b,int c){return a |
#if F
b |
#endif
c;}|},
      "b |";
    {|#if defined __has_include
int x;
#endif|},
      "defined __has_include";
    {|int f(int a){int y=0; if (a) {} else y=1; return y;}|},
      "if (a) {} else";
    {|int f(int,int,int,int);
int g(void){return f(0,
#if F
1,2,
#elif G
3,4,
#else
5,6,
#endif
7);}|},
      "6,\n";
    {|int f(int,int,...);
int g(void){return f(1,
#if F
2,3,
#endif
4);}|},
      "3,\n";
    (* An else-if opened inside a conditional directive. *)
    {|int f(int x) {
 if (x == 0) {
  return 0;
#if F
 } else if (x == 1) {
  return 1;
#endif
 } else {
  return 2;
 }
}|},
      "} else if (x == 1) {";
    {|int f(int x) {
 if (!x) {
  x = 1;
#if F
 } else if (x == 1) {
  x = 2;
 } else if (x == 2) {
  x = 3;
#endif
 } else {x = 4;}
 return x;
}|},
      "} else if (x == 2) {";
    {|int f(int x) {
 if (!x) {
  x++;
#if F
 } else if (x == 1) {
  if (x) { x += 3; }
#endif
 }
 return x;
}|},
      "if (x) {";
    (* Only the shared continuation owns the closing brace. *)
    {|int f(int x) {
#if F
 if (x == 2) {
#else
 if (x == 3) {
#endif
  x += 5;
 } else if (x) { x++; }
 return x;
}|},
      "if (x == 2) {";
    {|int f(int x) {
#ifdef F
 if (x > 0) {
#else
 if (x > 1) {
  x--;
#endif
  if (x) {x++;}
 } else {x = 0;}
 return x;
}|},
      "if (x > 0) {";
    {|int f(int x) {
#if F
 if (x == 1) {
#elif G
 if (x == 2) {
#else
 if (x == 3) {
#endif
  return 1;
 }
 return 0;
}|},
      "if (x == 3) {";
    {|int f(int x) {
#if F
 if (x == 1) {
#else
 if (x == 2) {
#endif
 } else {x++;}
 return x;
}|},
      "if (x == 1) {";
    (* Complete blocks, including empty bodies, keep both delimiters. *)
    {|int f(int x) {
#if F
 if (x) {}
#else
 if (!x) { x++; }
#endif
 return x;
}|},
      "if (x) {}";
    {|int f(int x) {if (x) {} else {x++;} {int v=x; x=v+1;} return x;}|},
      "if (x) {}";
    (* Unbalanced macro bodies and their synthetic call-site blocks. *)
    {|#define PUSH(a,b) {
#define POP(n) }
int f(int x) {
 PUSH(1,2);
 x++;
 POP(0);
 return x;
}|},
      "#define PUSH(a, b) {\n";
    {|#define START {
#define STOP }
int f(int x) {
 START
 x++;
 STOP
 return x;
}|},
      "#define START {\n";
    {|#define BEGIN(n) for (int i=0; i<(n); i++) {
#define END }
int f(int x) {
 BEGIN(3)
 x += i;
 END
 return x;
}|},
      "BEGIN(3)";
    {|#define BEGIN(n) for (int i=0; i<(n); i++) { if (!i) {continue;}
#define END }
int f(int x) {
 BEGIN(3)
 x += i;
 END
 return x;
}|},
      "if (!i) {";
    {|#define OPEN(x) {
#define CLOSE(x) }
int f(int x) {
 OPEN(0)
 { x++; }
 CLOSE(1)
 return x;
}|},
      "#define OPEN(x) {\n";
    {|#define OPEN(x) {
#define CLOSE(x) }
int f(int x) {
 OPEN(0)
 OPEN(1)
 x++;
 CLOSE(1)
 CLOSE(0)
 return x;
}|},
      "#define OPEN(x) {\n";
    {|#define START(n) if (n) {
#define STOP }
int f(int x) {
 START(x)
 x++;
 STOP
 return x;
}|},
      "if (n) {\n";
    (* Balanced macros and mixed physical / macro-supplied delimiters. *)
    {|#define STEP(x) { (x)++; }
int f(int x) {STEP(x) return x;}|},
      "#define STEP(x) {";
    {|#define EMPTY(x) {}
int f(int x) {EMPTY(x) return x;}|},
      "#define EMPTY(x) {}";
    {|#define OPEN() {
int f(int x) {
 OPEN()
 x++;
 }
 return x;
}|},
      "#define OPEN() {\n";
    {|#define CLOSE() }
int f(int x) {
 {
 x++;
 CLOSE()
 return x;
}|},
      "#define CLOSE() }";
    {|#define OPEN_TWICE(x) { {
#define CLOSE_TWICE(x) } }
int f(int x) {
 OPEN_TWICE(x)
 x++;
 CLOSE_TWICE(x)
 return x;
}|},
      "#define OPEN_TWICE(x) {";
    (* Multiple branches and repeated macro use. *)
    {|int f(int x) {
 if (!x) {
  x++;
#if F
 } else if (x == 1) {
  x = 3;
#elif G
 } else if (x == 2) {
  x = 4;
#endif
 } else {x=5;}
 return x;
}|},
      "} else if (x == 2) {";
    {|#define OPEN(x) {
#define CLOSE(x) }
int f(int x) {
 OPEN(0);
 if (x>0) {
   x++;
#if F
 } else if (x==0) {
   x += 5;
#endif
 } else {x--;}
 CLOSE(0);
 return x;
}|},
      "} else if (x == 0) {";
    {|#define BEGIN(n) for (int i=0; i<(n); i++) { if (i==0) { continue; }
#define END }
int f(int x) {
 BEGIN(3)
 if (i) {x += i;}
 END
 BEGIN(2)
 x += i;
 END
 return x;
}|},
      "BEGIN(2)";
  ]
