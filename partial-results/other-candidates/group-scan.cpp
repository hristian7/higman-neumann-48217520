#include <algorithm>
#include <array>
#include <cctype>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <vector>

using Map = std::array<int, 64>;

struct Law {
    int id, arity;
    std::vector<int> code;


    bool holds(const std::array<int, 4096> &op, int n) const {
        for (int x = 0; x < n; ++x)
          for (int y = 0; y < n; ++y)
            for (int z = 0; z < (arity >= 3 ? n : 1); ++z)
              for (int w = 0; w < (arity >= 4 ? n : 1); ++w) {
                int values[4]{x, y, z, w};
                int stack[16], top = 0;
                for (int step : code) {
                    if (step < 0) {
                        --top;
                        stack[top-1] = op[n*stack[top-1] + stack[top]];
                    } else {
                        stack[top++] = values[step];
                    }
                }
                if (stack[0] != x) return false;
              }
        return true;
    }
};

int entry(std::istream &input) {
    while (input && (input.peek() == '[' || input.peek() == ']' ||
                     input.peek() == ',' ||
                     (input.peek() >= 0 && std::isspace(static_cast<unsigned char>(input.peek()))))) {
        input.get();
    }
    int value;
    if (!(input >> value)) throw std::runtime_error("Malformed group file");
    return value;
}

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    std::ifstream equations(argv[1]);
    std::vector<Law> laws;
    Law law{}, reference{};
    int length;
    while (equations >> law.id >> law.arity >> length) {
        law.code.resize(length);
        for (auto &step : law.code) equations >> step;
        if (law.id == 42323216) reference = law;
        else if (law.id != 48217520) laws.push_back(law);
    }
    if (reference.code.empty() || laws.size() != 12) return 3;
    std::ifstream group(argv[2]);
    int n = entry(group), groupId = entry(group), r = entry(group);
    int order = entry(group), abelian = entry(group);
    if (n < 1 || n > 64) throw std::runtime_error("Group order outside 1–64");
    std::vector<int> generators(r);
    for (auto &g : generators) g = entry(group);
    std::array<int, 4096> product{}, op{};
    for (int i = 0; i < n*n; ++i) product[i] = entry(group);
    std::vector<Map> autos(order);
    for (auto &aut : autos)
        for (int i = 0; i < n; ++i) aut[i] = entry(group);
    Map inv{};
    for (int a=0; a<n; ++a)
        for (int b=0; b<n; ++b)
            if (product[a*n+b]==0) inv[a]=b;
    std::vector<uint64_t> checked(laws.size()), candidates(laws.size());
    uint64_t rejectedByConjugation=0;
    for (const auto &b : autos) {
        std::unordered_map<uint64_t, uint64_t> conjugators;
        for (int m=0; m<n; ++m) {
            uint64_t key=0;
            for (int g : generators) {
                int z=b[b[b[g]]];
                key=key*n+product[n*product[n*inv[m]+z]+m];
            }
            conjugators[key] |= uint64_t{1} << m;
        }
        for (const auto &a : autos) {
            uint64_t key=0;
            for (int g : generators) key=key*n+b[a[b[a[a[g]]]]];
            auto match=conjugators.find(key);
            uint64_t mask=match==conjugators.end()?0:match->second;
            if (n>8 && (a==b || mask==0)) {
                if (a!=b) rejectedByConjugation += n;
                continue;
            }
            for (int k=0; k<n; ++k) {
                int m=product[n*b[b[k]]+inv[b[a[k]]]];
                bool siblingAllowed=a!=b && (mask & (uint64_t{1} << m));
                if (a!=b && !siblingAllowed) ++rejectedByConjugation;
                if (n>8 && !siblingAllowed) continue;
                for (int x=0; x<n; ++x)
                    for (int y=0; y<n; ++y)
                        op[x*n+y]=product[n*product[n*a[x]+inv[b[y]]]+k];
                for (size_t j=0; j<laws.size(); ++j) {
                    const auto &test=laws[j];
                    if (test.id==48217671) {
                        if (a==b) continue;
                        if (!siblingAllowed && n>8) continue;
                    } else if (n>8) continue;
                    ++checked[j];
                    if (!test.holds(op,n)) continue;
                    if (test.id==48217671 && !siblingAllowed) {
                        throw std::runtime_error("Conjugation filter failed its unfiltered control");
                    }
                    ++candidates[j];
                    if (!reference.holds(op,n)) {
                        std::cerr << "HIT " << test.id << " group " << n << " " << groupId
                                  << " constant " << k << "\n";
                        for (int i=0; i<n; ++i) {
                            for (int j=0; j<n; ++j) std::cerr << op[n*i+j] << " ";
                            std::cerr << "\n";
                        }
                        return 1;
                    }
                }
            }
        }
    }
    for (size_t j=0; j<laws.size(); ++j)
        if (n<=8 || laws[j].id==48217671)
            std::cout << n << '\t' << groupId << '\t' << abelian << '\t' << order
                      << '\t' << laws[j].id << '\t' << checked[j] << '\t' << candidates[j]
                      << '\t' << (laws[j].id==48217671?rejectedByConjugation:0) << '\n';
}
