// c++ -std=c++17 -O3 -Wall -Wextra -pedantic check_completion.cpp -o check_completion
// Side 4 only. Use the published board as data, with no generating function.
#include <algorithm>
#include <array>
#include <cstddef>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>

using std::size_t;
using Board = std::array<int, 96>;
using Lines = std::array<int, 24>;
using Point = std::array<size_t, 3>;
constexpr int target = 96 * 97 / 2 / 8;

// Board(4).rows() from python/magic_t.py, lexicographic (x,y,z), one row per x.
constexpr Board original = {
    22,78,21,83,43,92,67,85,91,
    46,16,75,54,15,61,38,55,60,72,90,
    68,27,94,9,53,30,10,31,29,41,66,44,80,
    87,65,76,45,56,3,34,1,4,7,36,18,49,24,77,
    96,93,57,64,28,25,2,5,37,6,51,12,74,13,19,
    73,69,52,48,8,11,32,26,62,33,81,40,47,
    82,39,17,14,42,50,58,63,88,59,70,
    23,20,35,86,71,79,95,89,84
};

void require(bool ok, const char* msg) {
    if (!ok) throw std::runtime_error(msg);
}

// Recheck all labels and sum every cell directly into its x, y and z strips.
bool magic(const Board& board, const std::vector<Point>& points) {
    std::array<bool, 97> seen{};
    int sums[3][8]{};
    for (size_t j = 0; j < board.size(); ++j) {
        const int v = board[j];
        if (v < 1 || v > 96 || (original[j] > 24 && v != original[j])) return false;
        if (seen[static_cast<size_t>(v)]) return false;
        seen[static_cast<size_t>(v)] = true;
        const auto [x,y,z] = points[j];
        sums[0][x] += v;
        sums[1][y] += v;
        sums[2][z] += v;
    }
    for (const auto& axis : sums)
        for (int sum : axis)
            if (sum != target) return false;
    return true;
}

using Choice = std::array<int, 6>;

int main() {
    std::vector<Point> points;
    for (size_t x = 0; x < 8; ++x)
        for (size_t y = 0; y < 8; ++y)
            for (size_t z = 0; z < 8; ++z)
                if (x+y+z == 10 || x+y+z == 11) points.push_back({x,y,z});
    require(points.size() == 96 && magic(original, points), "invalid fixture");

    Lines need;
    need.fill(target);
    std::array<std::vector<size_t>, 24> holes;
    std::set<size_t> unused;
    for (size_t j = 0; j < points.size(); ++j) {
        if (original[j] <= 24) unused.insert(j);
        for (size_t a = 0; a < 3; ++a) {
            const size_t line = 8*a + points[j][a];
            if (original[j] > 24) need[line] -= original[j];
            else holes[line].push_back(j);
        }
    }

    // Discover two-hole equations; coincident pairs need only be used once.
    using Pair = std::array<size_t, 2>;
    std::map<int, std::set<Pair>, std::greater<int>> groups;
    for (size_t l = 0; l < holes.size(); ++l)
        if (holes[l].size() == 2) groups[need[l]].insert({holes[l][0], holes[l][1]});
    require(groups.size() == 3 && groups.count(0) == 0, "unexpected pair totals");
    groups[0] = {}; // Process the six remaining holes last (no pair constraints).
    std::vector<std::vector<size_t>> slots;
    std::vector<std::vector<Choice>> options;
    for (const auto& [sum, pairs] : groups) {
        const int top = static_cast<int>(unused.size());
        auto& pos = slots.emplace_back();
        if (sum != 0) {
            // The required total attains the maximum for six remaining labels.
            require(pairs.size() == 3 && 3*sum == 6*top-15, "block not forced");
            for (auto pair : pairs)
                for (auto j : pair) {
                    require(unused.erase(j) == 1, "overlapping pairs");
                    pos.push_back(j);
                }
        } else pos.assign(unused.begin(), unused.end());
        require(pos.size() == 6, "wrong group size");

        auto& choices = options.emplace_back();
        Choice v{};
        std::iota(v.begin(), v.end(), top-5);
        do {
            if (sum && (v[0]+v[1] != sum || v[2]+v[3] != sum || v[4]+v[5] != sum))
                continue;
            choices.push_back(v);
        } while (std::next_permutation(v.begin(), v.end()));
        std::cout << top-5 << ".." << top << ": " << choices.size() << " choices\n";
    }

    // Only the two-hole equations have been used to restrict the search.
    Board board = original;
    auto place = [&](size_t g, const Choice& v) {
        for (size_t k = 0; k < 6; ++k) board[slots[g][k]] = v[k];
    };
    size_t tested = 0, accepted = 0;
    for (const auto& a : options[0]) {
        place(0, a);
        for (const auto& b : options[1]) {
            place(1, b);
            for (const auto& c : options[2]) {
                place(2, c);
                for (const auto& d : options[3]) {
                    place(3, d);
                    ++tested;
                    if (magic(board, points)) ++accepted;
                }
            }
        }
    }
    std::cout << "tested " << tested << ", magic " << accepted << '\n';
    require(tested == 48*48*48*720, "incomplete enumeration");
}
